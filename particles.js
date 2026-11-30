const stage = document.getElementById("stage");
const canvas = document.getElementById("asciiCanvas");
const ctx = canvas.getContext("2d");

const imageInput = document.getElementById("imageInput");
const uploadBtn = document.getElementById("uploadBtn");
const centerUploadBtn = document.getElementById("centerUploadBtn");
const emptyHint = document.getElementById("emptyHint");
const hintText = document.getElementById("hintText");
const replayBtn = document.getElementById("replayBtn");
const bgModeBtn = document.getElementById("bgModeBtn");
const bgMoveBtn = document.getElementById("bgMoveBtn");
const hairWindBtn = document.getElementById("hairWindBtn");
const densitySlider = document.getElementById("densitySlider");
const windSlider = document.getElementById("windSlider");
const whiteSlider = document.getElementById("whiteSlider");
const blackSlider = document.getElementById("blackSlider");
const vividSlider = document.getElementById("vividSlider");

// Crisp ASCII character ramp used for both full-color subject and B&W background
const ASCII_RAMP = " .:-=+*#%@";

// Precomputed 720-bin polar heart lookup table for the in-code Heart ("লাভ") ripple
const HEART_LUT_SIZE = 720;
const HEART_LUT = new Float32Array(HEART_LUT_SIZE);
(function buildHeartLUT() {
  const samples = 4800;
  for (let i = 0; i < samples; i++) {
    const t = (i / samples) * Math.PI * 2;
    const hx = 16 * Math.pow(Math.sin(t), 3);
    const hy = -(
      13 * Math.cos(t) -
      5 * Math.cos(2 * t) -
      2 * Math.cos(3 * t) -
      Math.cos(4 * t)
    );
    const radius = Math.hypot(hx, hy) / 16;
    let angle = Math.atan2(hy, hx);
    if (angle < 0) angle += Math.PI * 2;
    const bin = Math.floor((angle / (Math.PI * 2)) * HEART_LUT_SIZE) % HEART_LUT_SIZE;
    HEART_LUT[bin] = radius;
  }
  for (let i = 0; i < HEART_LUT_SIZE; i++) {
    if (HEART_LUT[i] === 0) {
      const prev = HEART_LUT[(i - 1 + HEART_LUT_SIZE) % HEART_LUT_SIZE];
      const next = HEART_LUT[(i + 1) % HEART_LUT_SIZE];
      HEART_LUT[i] = prev || next || 0.8;
    }
  }
})();

let loadedImage = null;
let subjectMaskData = null; // { width, height, mask: Float32Array }
let particles = [];
let cellSizeRef = 8;
let cellHeightRef = 12;
let fontSize = 11;
let hairWindEnabled = true;
let bgMotionEnabled = true;
let pureBlackBg = false; // false = High-Contrast B&W Background, true = Pure Black
let time = 0;

// Rain-down intro animation state
let introTime = 0;
let introTotalDuration = 2.6;
let introComplete = false;
let postIntroBlend = 0;

// Cursor hover highlight + gentle localized wave ripple
const mouse = {
  x: -9999,
  y: -9999,
  active: false,
  radius: 88
};

// Single in-code Heart ("লাভ") pond ripple triggered on click/tap
let heartRipple = null;

function clamp(v, min, max) {
  return Math.max(min, Math.min(max, v));
}

function lerp(a, b, t) {
  return a + (b - a) * t;
}

function easeOutCubic(t) {
  return 1 - Math.pow(1 - t, 3);
}

function scrollToStage() {
  window.scrollTo({ top: 0, behavior: "smooth" });
}

function lumToChar(lum) {
  const idx = clamp(Math.floor(lum * (ASCII_RAMP.length - 1)), 1, ASCII_RAMP.length - 1);
  return ASCII_RAMP[idx];
}

function getHeartRadiusAt(dx, dy, scale) {
  let angle = Math.atan2(dy, dx);
  if (angle < 0) angle += Math.PI * 2;
  const bin = Math.floor((angle / (Math.PI * 2)) * HEART_LUT_SIZE) % HEART_LUT_SIZE;
  return scale * HEART_LUT[bin];
}

function isSkinTone(r, g, b) {
  const lum = (0.299 * r + 0.587 * g + 0.114 * b) / 255;
  return (
    r > 72 &&
    g > 38 &&
    b > 22 &&
    r > g &&
    r > b &&
    r - Math.min(g, b) > 13 &&
    lum > 0.24 &&
    lum < 0.92
  );
}

// Offline algorithmic fallback subject mask if CDN segmentation is unavailable
function computeFallbackSubjectMask(img) {
  const maxDim = 220;
  const scale = Math.min(1, maxDim / Math.max(img.width, img.height));
  const w = Math.max(32, Math.round(img.width * scale));
  const h = Math.max(32, Math.round(img.height * scale));

  const c = document.createElement("canvas");
  const cx = c.getContext("2d");
  c.width = w;
  c.height = h;
  cx.drawImage(img, 0, 0, w, h);
  const data = cx.getImageData(0, 0, w, h).data;

  const borderSamples = [];
  for (let x = 0; x < w; x += 2) {
    const topIdx = x * 4;
    borderSamples.push([data[topIdx], data[topIdx + 1], data[topIdx + 2]]);
  }
  for (let y = 0; y < Math.floor(h * 0.85); y += 2) {
    const lIdx = y * w * 4;
    const rIdx = (y * w + (w - 1)) * 4;
    borderSamples.push([data[lIdx], data[lIdx + 1], data[lIdx + 2]]);
    borderSamples.push([data[rIdx], data[rIdx + 1], data[rIdx + 2]]);
  }

  const mask = new Float32Array(w * h);
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) {
      const idx = (y * w + x) * 4;
      const r = data[idx];
      const g = data[idx + 1];
      const b = data[idx + 2];

      let minColorDist = 9999;
      for (let s = 0; s < borderSamples.length; s += 2) {
        const bs = borderSamples[s];
        const d = Math.hypot(r - bs[0], g - bs[1], b - bs[2]);
        if (d < minColorDist) minColorDist = d;
      }

      const nx = (x / w - 0.5) * 2;
      const ny = (y / h - 0.54) * 2;
      const centerWeight = clamp(1.25 - Math.hypot(nx * 1.15, ny * 0.85), 0, 1);
      const skinBonus = isSkinTone(r, g, b) ? 0.45 : 0;
      const diffScore = clamp((minColorDist - 24) / 48, 0, 1);

      mask[y * w + x] = clamp(diffScore * 0.72 + centerWeight * 0.35 + skinBonus, 0, 1);
    }
  }

  return { width: w, height: h, mask };
}

// Primary client-side AI person/subject segmentation
let segmenterInstance = null;
let segmenterBusy = false;

function extractSubjectMask(img) {
  return new Promise((resolve) => {
    if (typeof window.SelfieSegmentation === "undefined" || segmenterBusy) {
      resolve(computeFallbackSubjectMask(img));
      return;
    }

    let settled = false;
    const safetyTimer = setTimeout(() => {
      if (!settled) {
        settled = true;
        segmenterBusy = false;
        resolve(computeFallbackSubjectMask(img));
      }
    }, 5000);

    try {
      segmenterBusy = true;
      if (!segmenterInstance) {
        segmenterInstance = new window.SelfieSegmentation({
          locateFile: (file) =>
            `https://cdn.jsdelivr.net/npm/@mediapipe/selfie_segmentation/${file}`
        });
        segmenterInstance.setOptions({
          modelSelection: 1,
          selfieMode: false
        });
      }

      const maxDim = 640;
      const scale = Math.min(1, maxDim / Math.max(img.width, img.height));
      const procW = Math.round(img.width * scale);
      const procH = Math.round(img.height * scale);

      const procCanvas = document.createElement("canvas");
      procCanvas.width = procW;
      procCanvas.height = procH;
      procCanvas.getContext("2d").drawImage(img, 0, 0, procW, procH);

      segmenterInstance.onResults((results) => {
        if (settled) return;
        settled = true;
        clearTimeout(safetyTimer);
        segmenterBusy = false;

        if (!results || !results.segmentationMask) {
          resolve(computeFallbackSubjectMask(img));
          return;
        }

        const maskCanvas = document.createElement("canvas");
        maskCanvas.width = procW;
        maskCanvas.height = procH;
        const mCtx = maskCanvas.getContext("2d");
        mCtx.filter = "blur(3.5px)";
        mCtx.drawImage(results.segmentationMask, 0, 0, procW, procH);

        const mPixels = mCtx.getImageData(0, 0, procW, procH).data;
        const mask = new Float32Array(procW * procH);
        let subjectCount = 0;

        for (let i = 0; i < procW * procH; i++) {
          const val = mPixels[i * 4] / 255;
          mask[i] = val;
          if (val > 0.4) subjectCount++;
        }

        if (subjectCount < procW * procH * 0.025) {
          resolve(computeFallbackSubjectMask(img));
        } else {
          resolve({ width: procW, height: procH, mask });
        }
      });

      segmenterInstance.send({ image: procCanvas }).catch(() => {
        if (!settled) {
          settled = true;
          clearTimeout(safetyTimer);
          segmenterBusy = false;
          resolve(computeFallbackSubjectMask(img));
        }
      });
    } catch (_) {
      if (!settled) {
        settled = true;
        clearTimeout(safetyTimer);
        segmenterBusy = false;
        resolve(computeFallbackSubjectMask(img));
      }
    }
  });
}

class AsciiParticle {
  constructor(char, targetX, targetY, r, g, b, lum, row, col, totalRows, hairWeight, bgWeight) {
    this.char = char;
    this.targetX = targetX;
    this.targetY = targetY;
    this.baseR = r;
    this.baseG = g;
    this.baseB = b;
    this.lum = lum;
    this.row = row;
    this.col = col;
    this.totalRows = totalRows;
    this.hairWeight = hairWeight; // >0 ONLY on hair strands
    this.bgWeight = bgWeight; // >0 ONLY on B&W background objects (0 on main subject)
    this.phase = row * 0.14 + col * 0.09;

    this.x = targetX;
    this.y = targetY;
    this.fallSpeed = 0;
    this.setupRainDrop();
  }

  setupRainDrop() {
    const bottomToTopFactor = 1 - this.row / Math.max(1, this.totalRows - 1);
    const colStreamRipple = (Math.sin(this.col * 0.45) + 1) * 0.11;
    const randomDropOffset = Math.random() * 0.34;

    this.rainDelay = bottomToTopFactor * 0.68 + colStreamRipple + randomDropOffset;
    this.rainDuration = 1.48;
    this.startY = -24 - Math.random() * 140 - (1 - bottomToTopFactor) * 60;
    this.x = this.targetX;
    this.y = this.startY;
    this.fallSpeed = 0;
  }

  update(curIntroTime) {
    if (curIntroTime <= this.rainDelay) {
      this.y = this.startY;
      this.fallSpeed = 0;
      return;
    }

    const rawProgress = (curIntroTime - this.rainDelay) / this.rainDuration;
    if (rawProgress >= 1) {
      this.x = this.targetX;
      this.y = this.targetY;
      this.fallSpeed = 0;
    } else {
      const eased = easeOutCubic(rawProgress);
      this.x = this.targetX;
      this.y = this.startY + (this.targetY - this.startY) * eased;
      this.fallSpeed = Math.pow(1 - rawProgress, 2);
    }
  }

  draw(t) {
    if (this.y < -fontSize * 1.5) return;

    let r = this.baseR;
    let g = this.baseG;
    let b = this.baseB;
    let drawX = this.x;
    let drawY = this.y;

    // Subtle rain-drop trail while falling from the top
    if (this.fallSpeed > 0.06) {
      const trailAlpha1 = clamp(this.fallSpeed * 0.34, 0, 0.34);
      const trailAlpha2 = clamp(this.fallSpeed * 0.15, 0, 0.15);
      ctx.fillStyle = `rgba(${r}, ${g}, ${b}, ${trailAlpha1.toFixed(2)})`;
      ctx.fillText(this.char, drawX, drawY - cellHeightRef * 1.15);
      ctx.fillStyle = `rgba(${r}, ${g}, ${b}, ${trailAlpha2.toFixed(2)})`;
      ctx.fillText(this.char, drawX, drawY - cellHeightRef * 2.3);
    }

    if (postIntroBlend > 0.001) {
      // 1. Subtle Ambient Motion on B&W Background Objects (subject stays steady!)
      if (bgMotionEnabled && this.bgWeight > 0.01) {
        const bgAmp = cellSizeRef * 0.78 * this.bgWeight * postIntroBlend;
        const bgWaveX =
          (Math.sin(t * 1.55 + this.row * 0.09 + this.col * 0.055) +
            Math.cos(t * 2.35 - this.row * 0.06) * 0.42) *
          bgAmp;
        const bgWaveY =
          Math.cos(t * 1.35 + this.col * 0.075 - this.row * 0.05) * (bgAmp * 0.6);

        drawX += bgWaveX;
        drawY += bgWaveY;

        const pulse = Math.round(
          Math.sin(t * 2.1 + this.phase * 1.4) * 8 * this.bgWeight * postIntroBlend
        );
        r = clamp(r + pulse, 0, 255);
        g = clamp(g + pulse, 0, 255);
        b = clamp(b + pulse, 0, 255);
      }

      // 2. Natural Gentle Wind Wave ONLY on Hair (face, neck & dress-up stay steady)
      if (hairWindEnabled && this.hairWeight > 0.01) {
        const windStrength =
          (parseInt(windSlider.value, 10) / 100) * cellSizeRef * 0.78 * postIntroBlend;

        const primaryWave = Math.sin(t * 2.15 - this.row * 0.11 + this.col * 0.045);
        const secondaryRipple = Math.sin(t * 3.35 - this.row * 0.18 - this.col * 0.06) * 0.38;
        const microFlutter = Math.cos(t * 4.2 + this.phase) * 0.15;

        const swayX =
          (primaryWave + secondaryRipple + microFlutter) * windStrength * this.hairWeight;
        const swayY =
          Math.cos(t * 2.05 - this.row * 0.09 + this.col * 0.05) *
          (windStrength * 0.32) *
          this.hairWeight;

        drawX += swayX;
        drawY += swayY;
      }

      // 3. Clear Cursor Highlight + Small Gentle Wave Ripple around cursor
      if (mouse.active) {
        const dx = drawX - mouse.x;
        const dy = drawY - mouse.y;
        const dist = Math.hypot(dx, dy);

        if (dist < mouse.radius) {
          const norm = dist / mouse.radius;
          const envelope = Math.pow(1 - norm, 1.55) * postIntroBlend;

          const ringBoost = Math.exp(-Math.pow((norm - 0.72) / 0.14, 2)) * 0.35 * postIntroBlend;
          const highlightBoost = clamp(envelope * 0.74 + ringBoost, 0, 0.88);

          r = Math.min(255, Math.round(r + (255 - r) * highlightBoost + 34 * envelope));
          g = Math.min(255, Math.round(g + (255 - g) * highlightBoost + 34 * envelope));
          b = Math.min(255, Math.round(b + (255 - b) * highlightBoost + 42 * envelope));

          if (dist > 0.5) {
            const rippleWave = Math.sin(dist * 0.17 - t * 6.8) * envelope * 3.0;
            const verticalWave = Math.cos(dist * 0.15 - t * 5.6) * envelope * 1.6;
            drawX += (dx / dist) * rippleWave;
            drawY += (dy / dist) * (rippleWave * 0.65) + verticalWave;
          }
        }
      }

      // 4. Heart-Shaped ("লাভ আকারে") Pond Ripple INSIDE the portrait's ASCII characters
      if (heartRipple) {
        const dx = drawX - heartRipple.x;
        const dy = drawY - heartRipple.y;
        const dist = Math.hypot(dx, dy);

        if (dist > 0.5) {
          const targetHeartDist = getHeartRadiusAt(dx, dy, heartRipple.scale);
          const delta = dist - targetHeartDist;

          if (Math.abs(delta) < heartRipple.bandWidth) {
            const wavePhase = (delta / heartRipple.bandWidth) * Math.PI;
            const crest = Math.pow(Math.cos(wavePhase * 0.5), 2) * heartRipple.alpha;
            const slope = Math.sin(wavePhase) * heartRipple.alpha;

            const radialPush = crest * 6.2;
            drawX += (dx / dist) * radialPush;
            drawY += (dy / dist) * (radialPush * 0.72) - slope * 3.8;

            const glint = crest * 0.62;
            r = Math.min(255, Math.round(r + (255 - r) * glint + 22 * crest));
            g = Math.min(255, Math.round(g + (225 - g) * glint));
            b = Math.min(255, Math.round(b + (240 - b) * glint + 10 * crest));
          }
        }
      }
    }

    ctx.fillStyle = `rgb(${r}, ${g}, ${b})`;
    ctx.fillText(this.char, drawX, drawY);
  }
}

// Detect central face oval so facial features AND dress-up/body stay fixed while only hair moves
function detectFaceMask(pixels, maskGrid, cols, rows) {
  let sumC = 0,
    sumR = 0,
    count = 0;
  const skinPts = [];

  for (let r = Math.floor(rows * 0.08); r < Math.floor(rows * 0.72); r++) {
    for (let c = Math.floor(cols * 0.12); c < Math.floor(cols * 0.88); c++) {
      const cellIdx = r * cols + c;
      if (maskGrid[cellIdx] < 0.35) continue;
      const idx = cellIdx * 4;
      if (isSkinTone(pixels[idx], pixels[idx + 1], pixels[idx + 2])) {
        sumC += c;
        sumR += r;
        count++;
        skinPts.push({ c, r });
      }
    }
  }

  if (count < 16) {
    return {
      centerC: cols * 0.5,
      centerR: rows * 0.38,
      rx: cols * 0.22,
      ry: rows * 0.22
    };
  }

  const meanC = sumC / count;
  const meanR = sumR / count;

  let minC = cols,
    maxC = 0,
    minR = rows,
    maxR = 0;

  for (let i = 0; i < skinPts.length; i++) {
    const pt = skinPts[i];
    if (Math.abs(pt.c - meanC) < cols * 0.34 && Math.abs(pt.r - meanR) < rows * 0.32) {
      if (pt.c < minC) minC = pt.c;
      if (pt.c > maxC) maxC = pt.c;
      if (pt.r < minR) minR = pt.r;
      if (pt.r > maxR) maxR = pt.r;
    }
  }

  const centerC = (minC + maxC) * 0.5;
  const centerR = (minR + maxR) * 0.5;
  const rx = Math.max(cols * 0.16, (maxC - minC) * 0.45);
  const ry = Math.max(rows * 0.17, (maxR - minR) * 0.46);

  return { centerC, centerR, rx, ry };
}

function generatePortrait(img, preservePos = false) {
  const dpr = window.devicePixelRatio || 1;
  const viewW = stage.clientWidth;
  const viewH = stage.clientHeight;
  const isMobile = viewW < 600;

  canvas.width = viewW * dpr;
  canvas.height = viewH * dpr;
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);

  // Auto-trim pure black letterbox borders if any
  const tempCanvas = document.createElement("canvas");
  const tempCtx = tempCanvas.getContext("2d");
  tempCanvas.width = img.width;
  tempCanvas.height = img.height;
  tempCtx.drawImage(img, 0, 0);

  const raw = tempCtx.getImageData(0, 0, img.width, img.height).data;
  let trimMinX = img.width,
    trimMinY = img.height,
    trimMaxX = 0,
    trimMaxY = 0;

  for (let y = 0; y < img.height; y += 2) {
    for (let x = 0; x < img.width; x += 2) {
      const idx = (y * img.width + x) * 4;
      const lum = raw[idx] * 0.299 + raw[idx + 1] * 0.587 + raw[idx + 2] * 0.114;
      if (lum > 10) {
        if (x < trimMinX) trimMinX = x;
        if (x > trimMaxX) trimMaxX = x;
        if (y < trimMinY) trimMinY = y;
        if (y > trimMaxY) trimMaxY = y;
      }
    }
  }

  if (trimMaxX <= trimMinX || trimMaxY <= trimMinY) {
    trimMinX = 0;
    trimMinY = 0;
    trimMaxX = img.width;
    trimMaxY = img.height;
  }

  const cropW = trimMaxX - trimMinX;
  const cropH = trimMaxY - trimMinY;
  const imgAspect = cropH / Math.max(1, cropW);

  // Fit cleanly inside viewport (works cleanly for both 9:16 vertical portrait & 16:9 landscape)
  const usableW = viewW * 0.94;
  const usableH = viewH * 0.94;
  let fitW = usableW;
  let fitH = fitW * imgAspect;
  if (fitH > usableH) {
    fitH = usableH;
    fitW = fitH / imgAspect;
  }

  // Adaptive cell sizing: prevents overlapping glyphs on 9:16 vertical images & mobile screens
  const sliderVal = parseInt(densitySlider.value, 10); // 55 .. 135
  const clarityRatio = (sliderVal - 55) / (135 - 55);
  const minCellH = isMobile ? 8.0 : 9.2;
  const maxCellH = isMobile ? 15.8 : 19.2;
  const targetCellH = maxCellH - clarityRatio * (maxCellH - minCellH);
  const targetCellW = targetCellH * 0.62;

  const gridCols = Math.max(26, Math.round(fitW / targetCellW));
  const gridRows = Math.max(26, Math.round(fitH / targetCellH));

  const gridCellW = fitW / gridCols;
  const gridCellH = fitH / gridRows;
  cellSizeRef = gridCellW;
  cellHeightRef = gridCellH;

  // Guarantee glyph size never exceeds its cell bounds so every ASCII character is crisp & clear
  fontSize = Math.min(gridCellH * 0.88, (gridCellW / 0.6) * 0.92);

  const gridOffsetX = (viewW - fitW) / 2;
  const gridOffsetY = (viewH - fitH) / 2;

  // Sample cropped image pixels at exact grid resolution
  const sampleCanvas = document.createElement("canvas");
  sampleCanvas.width = gridCols;
  sampleCanvas.height = gridRows;
  const sampleCtx = sampleCanvas.getContext("2d");
  sampleCtx.drawImage(img, trimMinX, trimMinY, cropW, cropH, 0, 0, gridCols, gridRows);
  const pixels = sampleCtx.getImageData(0, 0, gridCols, gridRows).data;

  // Build subject mask canvas aligned with trimmed image
  const maskW = subjectMaskData ? subjectMaskData.width : img.width;
  const maskH = subjectMaskData ? subjectMaskData.height : img.height;
  const maskArr = subjectMaskData ? subjectMaskData.mask : null;

  const maskCanvas = document.createElement("canvas");
  maskCanvas.width = maskW;
  maskCanvas.height = maskH;
  const mCtx = maskCanvas.getContext("2d");
  const mImgData = mCtx.createImageData(maskW, maskH);

  for (let i = 0; i < maskW * maskH; i++) {
    const mVal = maskArr ? maskArr[i] : 1;
    const byteVal = Math.round(clamp(mVal, 0, 1) * 255);
    const p = i * 4;
    mImgData.data[p] = byteVal;
    mImgData.data[p + 1] = byteVal;
    mImgData.data[p + 2] = byteVal;
    mImgData.data[p + 3] = 255;
  }
  mCtx.putImageData(mImgData, 0, 0);

  const mTrimX = (trimMinX / img.width) * maskW;
  const mTrimY = (trimMinY / img.height) * maskH;
  const mTrimW = (cropW / img.width) * maskW;
  const mTrimH = (cropH / img.height) * maskH;

  const sampleMaskCanvas = document.createElement("canvas");
  sampleMaskCanvas.width = gridCols;
  sampleMaskCanvas.height = gridRows;
  const sampleMaskCtx = sampleMaskCanvas.getContext("2d");
  sampleMaskCtx.drawImage(maskCanvas, mTrimX, mTrimY, mTrimW, mTrimH, 0, 0, gridCols, gridRows);
  const maskPixels = sampleMaskCtx.getImageData(0, 0, gridCols, gridRows).data;

  const maskGrid = new Float32Array(gridRows * gridCols);
  for (let i = 0; i < gridRows * gridCols; i++) {
    maskGrid[i] = maskPixels[i * 4] / 255;
  }

  const faceMask = detectFaceMask(pixels, maskGrid, gridCols, gridRows);

  const whiteBoost = parseInt(whiteSlider.value, 10) / 100;
  const blackCutoff = parseInt(blackSlider.value, 10) / 100;
  const vividFactor = parseInt(vividSlider.value, 10) / 100;

  const rawLumGrid = new Float32Array(gridRows * gridCols);
  for (let i = 0; i < gridRows * gridCols; i++) {
    const pIdx = i * 4;
    rawLumGrid[i] =
      (0.299 * pixels[pIdx] + 0.587 * pixels[pIdx + 1] + 0.114 * pixels[pIdx + 2]) / 255;
  }

  const newParticles = [];

  for (let r = 0; r < gridRows; r++) {
    for (let c = 0; c < gridCols; c++) {
      const cellIdx = r * gridCols + c;
      const pIdx = cellIdx * 4;
      const subjectAlpha = maskGrid[cellIdx];

      if (pureBlackBg && subjectAlpha < 0.34) continue;

      const origR = pixels[pIdx];
      const origG = pixels[pIdx + 1];
      const origB = pixels[pIdx + 2];

      let pr = origR;
      let pg = origG;
      let pb = origB;

      // Crisp micro-contrast sharpening so every ASCII glyph shape stands out clearly
      let neighborSum = 0;
      let neighborCount = 0;
      for (let dr = -1; dr <= 1; dr++) {
        for (let dc = -1; dc <= 1; dc++) {
          if (dr === 0 && dc === 0) continue;
          const nr = r + dr;
          const nc = c + dc;
          if (nr >= 0 && nr < gridRows && nc >= 0 && nc < gridCols) {
            neighborSum += rawLumGrid[nr * gridCols + nc];
            neighborCount++;
          }
        }
      }
      const centerLum = rawLumGrid[cellIdx];
      const avgNeighbor = neighborCount > 0 ? neighborSum / neighborCount : centerLum;
      const edgeDelta = (centerLum - avgNeighbor) * 1.05;

      pr = clamp(pr + edgeDelta * 255, 0, 255);
      pg = clamp(pg + edgeDelta * 255, 0, 255);
      pb = clamp(pb + edgeDelta * 255, 0, 255);

      const gray = 0.299 * pr + 0.587 * pg + 0.114 * pb;

      // 1. Vivid photo colors for the main subject (face, hair & dress-up)
      let subR = clamp(gray + (pr - gray) * vividFactor, 0, 255);
      let subG = clamp(gray + (pg - gray) * vividFactor, 0, 255);
      let subB = clamp(gray + (pb - gray) * vividFactor, 0, 255);

      const subLum = (0.299 * subR + 0.587 * subG + 0.114 * subB) / 255;
      const stretchedLum = clamp((subLum - blackCutoff) / Math.max(0.15, 1 - blackCutoff), 0, 1);
      const highlightWeight = Math.pow(stretchedLum, 1.25) * (whiteBoost - 0.85);
      const whiteBlend = clamp(highlightWeight, 0, 0.92);
      const lift = 1 + (whiteBoost - 1) * 0.32;

      subR = clamp(subR * lift * (1 - whiteBlend) + 255 * whiteBlend, 0, 255);
      subG = clamp(subG * lift * (1 - whiteBlend) + 255 * whiteBlend, 0, 255);
      subB = clamp(subB * lift * (1 - whiteBlend) + 255 * whiteBlend, 0, 255);

      // 2. High-Contrast Black & White Monochrome for the Background:
      // Uses the exact same white-highlight and black-shadow contrast so white & black ASCII patterns show clearly
      const bgNormLum = clamp(gray / 255, 0, 1);
      if (bgNormLum <= blackCutoff) continue;

      const bgStretched = clamp(
        (bgNormLum - blackCutoff) / Math.max(0.15, 1 - blackCutoff),
        0,
        1
      );
      const bgHighlight = Math.pow(bgStretched, 1.15) * (whiteBoost - 0.85);
      const bgWhiteBlend = clamp(bgHighlight, 0, 0.88);
      const bgBaseGray = clamp(
        gray * lift * (1 - bgWhiteBlend) + 228 * bgWhiteBlend,
        55,
        222
      );
      const bwVal = Math.round(bgBaseGray);

      // Smooth feather blend (0.22 -> 0.52) so subject stays 100% vivid color & background stays 100% crisp B&W
      const subjectBlend = clamp((subjectAlpha - 0.22) / 0.30, 0, 1);
      const isBgCell = subjectBlend < 0.25;
      const bgWeight = clamp(1 - subjectBlend * 2.5, 0, 1);

      const finalR = Math.round(lerp(bwVal, subR, subjectBlend));
      const finalG = Math.round(lerp(bwVal, subG, subjectBlend));
      const finalB = Math.round(lerp(bwVal, subB, subjectBlend));

      const finalLum = clamp((0.299 * finalR + 0.587 * finalG + 0.114 * finalB) / 255, 0, 1);
      const ch = lumToChar(finalLum);

      // STRICT HAIR-ONLY MASK:
      // Subject face + neck + shoulders + dress-up stay 0 (steady); only hair around head sways slightly
      const normDx = (c - faceMask.centerC) / faceMask.rx;
      const normDy = (r - faceMask.centerR) / faceMask.ry;
      const faceDist = Math.hypot(normDx, normDy);

      const chinRow = faceMask.centerR + faceMask.ry * 0.98;
      const lowerBodyCutoffRow = faceMask.centerR + faceMask.ry * 1.42;

      let hairWeight = 0;
      if (!isBgCell && faceDist > 0.85 && r <= lowerBodyCutoffRow) {
        const bodyFade =
          r <= chinRow
            ? 1.0
            : clamp(1 - (r - chinRow) / Math.max(1, lowerBodyCutoffRow - chinRow), 0, 1);

        const inCentralNeckOrTorso = r > chinRow * 0.96 && Math.abs(normDx) < 0.92;

        if (!inCentralNeckOrTorso && bodyFade > 0.01) {
          const rootBlend = clamp((faceDist - 0.85) / 0.35, 0, 1);
          const smoothRoot = rootBlend * rootBlend * (3 - 2 * rootBlend);
          const skinGuard = isSkinTone(origR, origG, origB) ? 0.08 : 1.0;
          hairWeight = clamp(smoothRoot * bodyFade * skinGuard * 1.1, 0, 1.1);
        }
      }

      const tx = gridOffsetX + c * gridCellW;
      const ty = gridOffsetY + r * gridCellH;

      const p = new AsciiParticle(
        ch,
        tx,
        ty,
        finalR,
        finalG,
        finalB,
        finalLum,
        r,
        c,
        gridRows,
        hairWeight,
        bgWeight
      );

      if (preservePos) {
        p.rainDelay = 0;
        p.x = tx;
        p.y = ty;
        p.fallSpeed = 0;
      }

      newParticles.push(p);
    }
  }

  particles = newParticles;

  if (!preservePos) {
    introTime = 0;
    introComplete = false;
    postIntroBlend = 0;
  }
}

function triggerRainReplay() {
  scrollToStage();
  heartRipple = null;
  introTime = 0;
  introComplete = false;
  postIntroBlend = 0;
  for (let i = 0; i < particles.length; i++) {
    particles[i].setupRainDrop();
  }
}

let lastTimestamp = performance.now();

function animate(now) {
  const dt = Math.min(0.05, (now - lastTimestamp) / 1000);
  lastTimestamp = now;
  time += dt;

  ctx.fillStyle = "#000000";
  ctx.fillRect(0, 0, stage.clientWidth, stage.clientHeight);

  if (loadedImage) {
    if (!introComplete) {
      introTime += dt;
      if (introTime >= introTotalDuration) {
        introComplete = true;
      }
    } else if (postIntroBlend < 1) {
      postIntroBlend = Math.min(1, postIntroBlend + dt * 1.8);
    }
  }

  if (heartRipple) {
    heartRipple.scale += heartRipple.speed * dt;
    const progress = heartRipple.scale / heartRipple.maxScale;
    heartRipple.alpha = Math.max(0, 1 - Math.pow(progress, 1.3));
    if (progress >= 1) {
      heartRipple = null;
    }
  }

  if (mouse.active && loadedImage && postIntroBlend > 0.05) {
    const grad = ctx.createRadialGradient(
      mouse.x,
      mouse.y,
      2,
      mouse.x,
      mouse.y,
      mouse.radius * 1.2
    );
    grad.addColorStop(0, `rgba(255, 255, 255, ${(0.15 * postIntroBlend).toFixed(3)})`);
    grad.addColorStop(0.6, `rgba(255, 255, 255, ${(0.055 * postIntroBlend).toFixed(3)})`);
    grad.addColorStop(1, "rgba(255, 255, 255, 0)");
    ctx.fillStyle = grad;
    ctx.fillRect(0, 0, stage.clientWidth, stage.clientHeight);
  }

  ctx.font = `700 ${fontSize}px "Consolas", "Courier New", monospace`;
  ctx.textBaseline = "top";

  for (let i = 0; i < particles.length; i++) {
    particles[i].update(introTime);
    particles[i].draw(time);
  }

  requestAnimationFrame(animate);
}

function loadFile(file) {
  if (!file || !file.type.startsWith("image/")) return;
  const reader = new FileReader();
  reader.onload = (e) => {
    const img = new Image();
    img.onload = async () => {
      hintText.textContent = "Preparing Living Portrait...";
      centerUploadBtn.style.display = "none";
      emptyHint.style.display = "flex";

      subjectMaskData = await extractSubjectMask(img);
      loadedImage = img;
      heartRipple = null;
      emptyHint.style.display = "none";
      centerUploadBtn.style.display = "inline-block";
      hintText.textContent = "Upload a portrait photo to generate Living Color ASCII";

      scrollToStage();
      generatePortrait(img, false);
    };
    img.src = e.target.result;
  };
  reader.readAsDataURL(file);
}

function triggerHeartRipple(clientX, clientY) {
  if (!loadedImage || !introComplete) return;
  const rect = canvas.getBoundingClientRect();
  const tapX = clientX - rect.left;
  const tapY = clientY - rect.top;

  const w = stage.clientWidth;
  const h = stage.clientHeight;
  const farthestCorner = Math.max(
    Math.hypot(tapX, tapY),
    Math.hypot(w - tapX, tapY),
    Math.hypot(tapX, h - tapY),
    Math.hypot(w - tapX, h - tapY)
  );

  heartRipple = {
    x: tapX,
    y: tapY,
    scale: 6,
    maxScale: farthestCorner * 1.25,
    speed: Math.max(410, farthestCorner * 0.72),
    bandWidth: 42,
    alpha: 1
  };
}

// Mouse & Touch Events (Desktop + Mobile)
canvas.addEventListener("click", (e) => {
  triggerHeartRipple(e.clientX, e.clientY);
});

window.addEventListener("mousemove", (e) => {
  const rect = canvas.getBoundingClientRect();
  mouse.x = e.clientX - rect.left;
  mouse.y = e.clientY - rect.top;
  mouse.active = true;
});

window.addEventListener("mouseleave", () => {
  mouse.active = false;
});

canvas.addEventListener(
  "touchstart",
  (e) => {
    if (e.touches.length > 0) {
      const t = e.touches[0];
      const rect = canvas.getBoundingClientRect();
      mouse.x = t.clientX - rect.left;
      mouse.y = t.clientY - rect.top;
      mouse.active = true;
      triggerHeartRipple(t.clientX, t.clientY);
    }
  },
  { passive: true }
);

canvas.addEventListener(
  "touchmove",
  (e) => {
    if (e.touches.length > 0) {
      const t = e.touches[0];
      const rect = canvas.getBoundingClientRect();
      mouse.x = t.clientX - rect.left;
      mouse.y = t.clientY - rect.top;
      mouse.active = true;
    }
  },
  { passive: true }
);

canvas.addEventListener("touchend", () => {
  setTimeout(() => {
    mouse.active = false;
  }, 550);
});

// Controls & Sliders
uploadBtn.addEventListener("click", () => imageInput.click());
centerUploadBtn.addEventListener("click", () => imageInput.click());
imageInput.addEventListener("change", (e) => loadFile(e.target.files[0]));

window.addEventListener("dragover", (e) => e.preventDefault());
window.addEventListener("drop", (e) => {
  e.preventDefault();
  if (e.dataTransfer.files.length > 0) loadFile(e.dataTransfer.files[0]);
});

replayBtn.addEventListener("click", () => {
  if (loadedImage) triggerRainReplay();
});

bgModeBtn.addEventListener("click", () => {
  pureBlackBg = !pureBlackBg;
  bgModeBtn.textContent = `Background: ${pureBlackBg ? "Pure Black" : "Dark B&W"}`;
  bgModeBtn.classList.toggle("active", !pureBlackBg);
  if (loadedImage) generatePortrait(loadedImage, true);
});

bgMoveBtn.addEventListener("click", () => {
  bgMotionEnabled = !bgMotionEnabled;
  bgMoveBtn.textContent = `Bg Motion: ${bgMotionEnabled ? "ON" : "OFF"}`;
  bgMoveBtn.classList.toggle("active", bgMotionEnabled);
});

hairWindBtn.addEventListener("click", () => {
  hairWindEnabled = !hairWindEnabled;
  hairWindBtn.textContent = `Hair Wind: ${hairWindEnabled ? "ON" : "OFF"}`;
  hairWindBtn.classList.toggle("active", hairWindEnabled);
});

densitySlider.addEventListener("input", () => {
  if (loadedImage) generatePortrait(loadedImage, true);
});

windSlider.addEventListener("input", () => {});

whiteSlider.addEventListener("input", () => {
  if (loadedImage) generatePortrait(loadedImage, true);
});

blackSlider.addEventListener("input", () => {
  if (loadedImage) generatePortrait(loadedImage, true);
});

vividSlider.addEventListener("input", () => {
  if (loadedImage) generatePortrait(loadedImage, true);
});

window.addEventListener("resize", () => {
  if (loadedImage) generatePortrait(loadedImage, true);
});

requestAnimationFrame(animate);