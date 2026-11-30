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

// Full-bodied characters for the subject so original photo colors stay rich & bold (no tiny dots),
// and full tonal ramp for the B&W background
const SUBJECT_RAMP = ":-=+*#%@";
const BG_RAMP = " .:-=+*#%@";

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
let cellHeightRef = 13;
let fontSize = 12;
let hairWindEnabled = true;
let bgMotionEnabled = true;
let pureBlackBg = false; // false = Visible High-Contrast B&W Background, true = Pure Black
let time = 0;

// Rain-down intro animation state
let introTime = 0;
let introTotalDuration = 2.5;
let introComplete = false;
let postIntroBlend = 0;

// Cursor hover wave + bright lens interaction
const mouse = {
  x: -9999,
  y: -9999,
  active: false,
  radius: 135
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

function lumToSubjectChar(lum) {
  const idx = clamp(Math.floor(lum * SUBJECT_RAMP.length), 0, SUBJECT_RAMP.length - 1);
  return SUBJECT_RAMP[idx];
}

function lumToBgChar(lum) {
  const idx = clamp(Math.floor(lum * (BG_RAMP.length - 1)), 1, BG_RAMP.length - 1);
  return BG_RAMP[idx];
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
        mCtx.filter = "blur(3px)";
        mCtx.drawImage(results.segmentationMask, 0, 0, procW, procH);

        const mPixels = mCtx.getImageData(0, 0, procW, procH).data;
        const mask = new Float32Array(procW * procH);
        let subjectCount = 0;

        for (let i = 0; i < procW * procH; i++) {
          const val = mPixels[i * 4] / 255;
          mask[i] = val;
          if (val > 0.35) subjectCount++;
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
        const bgAmp = cellSizeRef * 0.72 * this.bgWeight * postIntroBlend;
        const bgWaveX =
          (Math.sin(t * 1.55 + this.row * 0.09 + this.col * 0.055) +
            Math.cos(t * 2.35 - this.row * 0.06) * 0.42) *
          bgAmp;
        const bgWaveY =
          Math.cos(t * 1.35 + this.col * 0.075 - this.row * 0.05) * (bgAmp * 0.6);

        drawX += bgWaveX;
        drawY += bgWaveY;

        const pulse = Math.round(
          Math.sin(t * 2.1 + this.phase * 1.4) * 9 * this.bgWeight * postIntroBlend
        );
        r = clamp(r + pulse, 0, 255);
        g = clamp(g + pulse, 0, 255);
        b = clamp(b + pulse, 0, 255);
      }

      // 2. Natural Gentle Wind Wave ONLY on Hair (face, neck & dress-up stay steady)
      if (hairWindEnabled && this.hairWeight > 0.01) {
        const windStrength =
          (parseInt(windSlider.value, 10) / 100) * cellSizeRef * 0.75 * postIntroBlend;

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

      // 3. Clearly Visible Cursor Wave + Luminous Highlight on Hover/Drag
      if (mouse.active) {
        const dx = drawX - mouse.x;
        const dy = drawY - mouse.y;
        const dist = Math.hypot(dx, dy);

        if (dist < mouse.radius) {
          const norm = dist / mouse.radius;
          const envelope = Math.pow(1 - norm, 1.35) * postIntroBlend;

          const ringBoost = Math.exp(-Math.pow((norm - 0.78) / 0.11, 2)) * 0.65 * postIntroBlend;
          const highlightBoost = clamp(envelope * 0.82 + ringBoost, 0, 0.95);

          r = Math.min(255, Math.round(r + (255 - r) * highlightBoost + 55 * envelope));
          g = Math.min(255, Math.round(g + (255 - g) * highlightBoost + 55 * envelope));
          b = Math.min(255, Math.round(b + (255 - b) * highlightBoost + 65 * envelope));

          if (dist > 0.5) {
            const radialPush = envelope * 6.5;
            const rippleWave = Math.sin(dist * 0.18 - t * 8.0) * envelope * 4.5;
            const verticalWave = Math.cos(dist * 0.16 - t * 6.5) * envelope * 2.6;
            drawX += (dx / dist) * (radialPush + rippleWave);
            drawY += (dy / dist) * (radialPush * 0.75 + rippleWave * 0.7) + verticalWave;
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

            const radialPush = crest * 6.5;
            drawX += (dx / dist) * radialPush;
            drawY += (dy / dist) * (radialPush * 0.72) - slope * 4.0;

            const glint = crest * 0.68;
            r = Math.min(255, Math.round(r + (255 - r) * glint + 25 * crest));
            g = Math.min(255, Math.round(g + (225 - g) * glint));
            b = Math.min(255, Math.round(b + (240 - b) * glint + 12 * crest));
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
      if (maskGrid[cellIdx] < 0.25) continue;
      const idx = cellIdx * 4;
      if (isSkinTone(pixels[idx], pixels[idx + 1], pixels[idx + 2])) {
        sumC += c;
        sumR += r;
        count++;
        skinPts.push({ c, r });
      }
    }
  }

  if (count < 12) {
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

  mouse.radius = isMobile ? 105 : 135;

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
      if (lum > 6) {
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
  const usableW = viewW * 0.95;
  const usableH = viewH * 0.95;
  let fitW = usableW;
  let fitH = fitW * imgAspect;
  if (fitH > usableH) {
    fitH = usableH;
    fitW = fitH / imgAspect;
  }

  // Larger, clearly legible ASCII character sizing (not tiny dots!)
  const sliderVal = parseInt(densitySlider.value, 10); // 45 .. 125
  const clarityRatio = clamp((sliderVal - 45) / (125 - 45), 0, 1);
  const minCellH = isMobile ? 8.2 : 9.4;
  const maxCellH = isMobile ? 16.5 : 19.5;
  const targetCellH = maxCellH - clarityRatio * (maxCellH - minCellH);
  const targetCellW = targetCellH * 0.62;

  const gridCols = Math.max(28, Math.round(fitW / targetCellW));
  const gridRows = Math.max(28, Math.round(fitH / targetCellH));

  const gridCellW = fitW / gridCols;
  const gridCellH = fitH / gridRows;
  cellSizeRef = gridCellW;
  cellHeightRef = gridCellH;

  // Bold, readable font size filling each cell cleanly without overlapping
  fontSize = Math.min(gridCellH * 0.93, (gridCellW / 0.58) * 0.95);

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

  const brightnessFactor = parseInt(whiteSlider.value, 10) / 100;
  const blackCutoff = parseInt(blackSlider.value, 10) / 100;
  const vividFactor = parseInt(vividSlider.value, 10) / 100;

  const rawLumGrid = new Float32Array(gridRows * gridCols);
  let bgMinLum = 1.0;
  let bgMaxLum = 0.0;

  for (let i = 0; i < gridRows * gridCols; i++) {
    const pIdx = i * 4;
    const lum =
      (0.299 * pixels[pIdx] + 0.587 * pixels[pIdx + 1] + 0.114 * pixels[pIdx + 2]) / 255;
    rawLumGrid[i] = lum;
    if (maskGrid[i] < 0.26) {
      if (lum < bgMinLum) bgMinLum = lum;
      if (lum > bgMaxLum) bgMaxLum = lum;
    }
  }

  const bgLumSpan = Math.max(0.12, bgMaxLum - bgMinLum);
  const newParticles = [];

  for (let r = 0; r < gridRows; r++) {
    for (let c = 0; c < gridCols; c++) {
      const cellIdx = r * gridCols + c;
      const pIdx = cellIdx * 4;
      const subjectAlpha = maskGrid[cellIdx];

      if (pureBlackBg && subjectAlpha < 0.26) continue;

      const origR = pixels[pIdx];
      const origG = pixels[pIdx + 1];
      const origB = pixels[pIdx + 2];

      // 1. PURE ORIGINAL PHOTO COLORS for the subject:
      // Preserves true skin tones, hair & outfit hues while compensating for black gaps between ASCII letters
      const gray = 0.299 * origR + 0.587 * origG + 0.114 * origB;
      let subR = clamp(gray + (origR - gray) * vividFactor, 0, 255);
      let subG = clamp(gray + (origG - gray) * vividFactor, 0, 255);
      let subB = clamp(gray + (origB - gray) * vividFactor, 0, 255);

      // Perceptual gamma lift so true colors look bright and accurate on #000000 canvas without washing out
      subR = clamp(Math.pow(subR / 255, 0.85) * 255 * brightnessFactor, 0, 255);
      subG = clamp(Math.pow(subG / 255, 0.85) * 255 * brightnessFactor, 0, 255);
      subB = clamp(Math.pow(subB / 255, 0.85) * 255 * brightnessFactor, 0, 255);

      // Keep dark hair, eyes & dark clothes visible instead of disappearing into black
      const maxChan = Math.max(subR, subG, subB);
      if (maxChan < 38) {
        const floorScale = 38 / Math.max(10, maxChan);
        subR = clamp(subR * Math.min(2.6, floorScale), 26, 255);
        subG = clamp(subG * Math.min(2.6, floorScale), 24, 255);
        subB = clamp(subB * Math.min(2.6, floorScale), 22, 255);
      }

      const subLum = (0.299 * subR + 0.587 * subG + 0.114 * subB) / 255;

      // 2. VISIBLE High-Contrast Black & White Monochrome for the Background
      const origLum = gray / 255;
      const relBgLum = clamp((origLum - bgMinLum) / bgLumSpan, 0, 1);
      const contrastedBg = clamp(Math.pow(relBgLum, 0.92), 0, 1);
      const bwVal = Math.round(45 + contrastedBg * 150);

      // Lock subject firmly to 100% original color (never lets face/skin/clothes turn gray)
      let subjectBlend = clamp((subjectAlpha - 0.22) / 0.16, 0, 1);
      if (isSkinTone(origR, origG, origB) && subjectAlpha > 0.15) {
        subjectBlend = Math.max(subjectBlend, 0.95);
      }
      const isBgCell = subjectBlend < 0.35;
      const bgWeight = clamp(1 - subjectBlend * 2.5, 0, 1);

      if (!isBgCell && subLum < blackCutoff * 0.7 && blackCutoff > 0.08) continue;

      const finalR = Math.round(lerp(bwVal, subR, subjectBlend));
      const finalG = Math.round(lerp(bwVal, subG, subjectBlend));
      const finalB = Math.round(lerp(bwVal, subB, subjectBlend));

      const finalLum = clamp((0.299 * finalR + 0.587 * finalG + 0.114 * finalB) / 255, 0, 1);
      const ch = isBgCell ? lumToBgChar(contrastedBg) : lumToSubjectChar(finalLum);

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

  // Visible luminous cursor aura & ripple ring so cursor movement is clearly noticeable
  if (mouse.active && loadedImage && postIntroBlend > 0.05) {
    const grad = ctx.createRadialGradient(
      mouse.x,
      mouse.y,
      4,
      mouse.x,
      mouse.y,
      mouse.radius * 1.15
    );
    grad.addColorStop(0, `rgba(255, 255, 255, ${(0.22 * postIntroBlend).toFixed(3)})`);
    grad.addColorStop(0.55, `rgba(255, 255, 255, ${(0.08 * postIntroBlend).toFixed(3)})`);
    grad.addColorStop(1, "rgba(255, 255, 255, 0)");
    ctx.fillStyle = grad;
    ctx.fillRect(0, 0, stage.clientWidth, stage.clientHeight);

    ctx.beginPath();
    ctx.arc(mouse.x, mouse.y, mouse.radius * 0.78, 0, Math.PI * 2);
    ctx.strokeStyle = `rgba(255, 255, 255, ${(0.24 * postIntroBlend).toFixed(3)})`;
    ctx.lineWidth = 1.5;
    ctx.stroke();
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
  bgModeBtn.textContent = `Background: ${pureBlackBg ? "Pure Black" : "B&W"}`;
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
