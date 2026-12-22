// Flagship curated HTML5 applications for unimlOS.
// Each app executes strictly inside <iframe sandbox="allow-scripts"> with SANDBOX_CSP
// and communicates with the attested desktop solely through window.unimlOS.
(function (scope) {
  "use strict";

  const SNAKE_HTML = `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>
  * { box-sizing: border-box; }
  :root {
    --bg: #0f1312; --card: #161c1a; --line: #27322e; --ink: #e9ebe7;
    --muted: #8b9691; --acc: #43c59e; --hot: #ff6b6b; --gold: #f4c464;
  }
  body {
    margin: 0; height: 100vh; overflow: hidden; display: flex; flex-direction: column;
    background: var(--bg); color: var(--ink); font: 13px/1.4 system-ui, -apple-system, sans-serif;
    padding: 10px 12px; gap: 8px; user-select: none;
  }
  header {
    flex-shrink: 0; display: flex; align-items: center; justify-content: space-between; gap: 8px;
    flex-wrap: wrap; background: var(--card); border: 1px solid var(--line); border-radius: 10px;
    padding: 7px 12px;
  }
  .stats { display: flex; gap: 14px; align-items: center; flex-wrap: wrap; }
  .stat { font: 600 12px ui-monospace, monospace; color: var(--muted); }
  .stat b { color: var(--ink); font-size: 13px; margin-left: 4px; }
  .stat.hi b { color: var(--gold); }
  .btns { display: flex; gap: 6px; align-items: center; }
  button {
    font: 600 12px system-ui, sans-serif; padding: 5px 11px; border-radius: 7px;
    border: 1px solid var(--line); background: #202825; color: var(--ink); cursor: pointer;
  }
  button.primary { background: var(--acc); border-color: var(--acc); color: #0c1411; }
  button.ai { border-color: #2f5e4e; color: #8be6c8; background: #142620; }
  button:disabled { opacity: 0.45; cursor: default; }
  main {
    flex: 1; min-height: 0; display: flex; align-items: center; justify-content: center;
    position: relative;
  }
  .stage {
    position: relative; height: 100%; max-height: 100%; aspect-ratio: 1 / 1; max-width: 100%;
    border-radius: 12px; overflow: hidden; border: 1.5px solid var(--acc);
    box-shadow: 0 0 28px rgba(67, 197, 158, 0.12), inset 0 0 24px rgba(0, 0, 0, 0.45);
    background: #121716;
  }
  canvas { display: block; width: 100%; height: 100%; }
  .overlay {
    position: absolute; inset: 0; display: flex; flex-direction: column; align-items: center;
    justify-content: center; gap: 8px; background: rgba(12, 16, 15, 0.72);
    text-align: center; padding: 16px; transition: opacity 140ms ease;
  }
  .overlay[hidden] { display: none; }
  .overlay h2 { margin: 0; font-size: 20px; letter-spacing: 0.04em; color: var(--acc); }
  .overlay.over h2 { color: var(--hot); }
  .overlay p { margin: 0; color: var(--muted); font-size: 12px; max-width: 280px; }
  footer {
    flex-shrink: 0; display: flex; align-items: center; justify-content: space-between; gap: 10px;
    background: var(--card); border: 1px solid var(--line); border-radius: 10px; padding: 6px 12px;
  }
  .coach {
    flex: 1; min-width: 0; font: 12px/1.35 ui-monospace, monospace; color: #a7d8c7;
    white-space: nowrap; overflow: hidden; text-overflow: ellipsis;
  }
  .dpad { display: flex; gap: 4px; align-items: center; }
  .dpad button { padding: 4px 8px; font-size: 12px; min-width: 28px; }
</style>
</head>
<body>
  <header>
    <div class="stats">
      <div class="stat">SCORE<b id="sScore">0</b></div>
      <div class="stat hi">BEST<b id="sBest">0</b></div>
      <div class="stat">LVL<b id="sLvl">1</b></div>
      <div class="stat">SPEED<b id="sSpd">1.0x</b></div>
    </div>
    <div class="btns">
      <button id="bStart" class="primary" type="button">Start</button>
      <button id="bPause" type="button">Pause</button>
      <button id="bRestart" type="button">Restart</button>
      <button id="bSound" type="button" title="Toggle WebAudio SFX">SFX: On</button>
      <button id="bCoach" class="ai" type="button">AI Tip</button>
    </div>
  </header>
  <main>
    <div class="stage">
      <canvas id="cv" width="440" height="440"></canvas>
      <div id="ov" class="overlay">
        <h2 id="ovTitle">NEON SNAKE</h2>
        <p id="ovSub">Press Arrow / WASD or Start to launch. Eat glowing cores without hitting walls or your tail.</p>
        <button id="bOvGo" class="primary" type="button">Launch Round</button>
      </div>
    </div>
  </main>
  <footer>
    <div id="coachMsg" class="coach">Arrow / WASD to steer · Space pauses · High score saved via unimlOS</div>
    <div class="dpad" aria-label="Directional controls">
      <button type="button" data-dir="L">◀</button>
      <button type="button" data-dir="U">▲</button>
      <button type="button" data-dir="D">▼</button>
      <button type="button" data-dir="R">▶</button>
    </div>
  </footer>
<script>
  const GRID = 22, CELL = 20;
  const cv = document.getElementById("cv"), ctx = cv.getContext("2d");
  const sScore = document.getElementById("sScore"), sBest = document.getElementById("sBest");
  const sLvl = document.getElementById("sLvl"), sSpd = document.getElementById("sSpd");
  const ov = document.getElementById("ov"), ovTitle = document.getElementById("ovTitle"), ovSub = document.getElementById("ovSub");
  const bStart = document.getElementById("bStart"), bPause = document.getElementById("bPause");
  const bRestart = document.getElementById("bRestart"), bSound = document.getElementById("bSound");
  const bCoach = document.getElementById("bCoach"), bOvGo = document.getElementById("bOvGo");
  const coachMsg = document.getElementById("coachMsg");

  let snake = [], dir = { x: 1, y: 0 }, queue = [], food = { x: 15, y: 11 };
  let score = 0, best = Number(localStorage.getItem("neon_snake_best") || 0) || 0, level = 1;
  let state = "ready", tickTimer = null, particles = [], sfxOn = true, audioCtx = null;
  sBest.textContent = String(best);

  if (window.unimlOS && window.unimlOS.kvGet) {
    window.unimlOS.kvGet("snake:best").then((v) => {
      const n = Number(v);
      if (Number.isFinite(n) && n > best) {
        best = n;
        sBest.textContent = String(best);
        localStorage.setItem("neon_snake_best", String(best));
      }
    }).catch(() => {});
  }

  function tone(freq, dur, type) {
    if (!sfxOn) return;
    try {
      if (!audioCtx) audioCtx = new (window.AudioContext || window.webkitAudioContext)();
      if (audioCtx.state === "suspended") audioCtx.resume();
      const osc = audioCtx.createOscillator(), gain = audioCtx.createGain();
      osc.type = type || "triangle";
      osc.frequency.setValueAtTime(freq, audioCtx.currentTime);
      gain.gain.setValueAtTime(0.08, audioCtx.currentTime);
      gain.gain.exponentialRampToValueAtTime(0.001, audioCtx.currentTime + dur);
      osc.connect(gain); gain.connect(audioCtx.destination);
      osc.start(); osc.stop(audioCtx.currentTime + dur);
    } catch (_e) {}
  }

  function freeCell() {
    const free = [];
    for (let x = 0; x < GRID; x++) {
      for (let y = 0; y < GRID; y++) {
        if (!snake.some((s) => s.x === x && s.y === y)) free.push({ x, y });
      }
    }
    return free.length ? free[Math.floor(Math.random() * free.length)] : { x: 0, y: 0 };
  }

  function tickDelayMs() {
    return Math.max(52, 128 - (level - 1) * 10);
  }

  function updateHud() {
    sScore.textContent = String(score);
    sBest.textContent = String(best);
    sLvl.textContent = String(level);
    sSpd.textContent = (128 / tickDelayMs()).toFixed(1) + "x";
  }

  function setOverlay(kind, title, sub, btnText) {
    if (!kind) { ov.hidden = true; return; }
    ov.hidden = false;
    ov.className = "overlay " + kind;
    ovTitle.textContent = title;
    ovSub.textContent = sub;
    bOvGo.textContent = btnText;
  }

  function resetRound(autoStart) {
    clearTimeout(tickTimer);
    snake = [{ x: 10, y: 11 }, { x: 9, y: 11 }, { x: 8, y: 11 }];
    dir = { x: 1, y: 0 };
    queue = [];
    food = freeCell();
    score = 0; level = 1; particles = [];
    updateHud();
    if (autoStart) {
      state = "running";
      setOverlay(null);
      bPause.textContent = "Pause";
      scheduleTick();
    } else {
      state = "ready";
      setOverlay("ready", "NEON SNAKE", "Press Arrow / WASD or Start to launch.", "Launch Round");
      draw();
    }
  }

  function saveBest(next) {
    best = next;
    localStorage.setItem("neon_snake_best", String(best));
    if (window.unimlOS && window.unimlOS.kvSet) {
      window.unimlOS.kvSet("snake:best", best).catch(() => {});
    }
  }

  function queueDir(nx, ny) {
    const last = queue.length ? queue[queue.length - 1] : dir;
    if (last.x + nx === 0 && last.y + ny === 0) return;
    if (last.x === nx && last.y === ny) return;
    if (queue.length < 2) queue.push({ x: nx, y: ny });
  }

  function spawnBurst(cx, cy) {
    for (let i = 0; i < 10; i++) {
      const a = (Math.PI * 2 * i) / 10;
      particles.push({ x: cx, y: cy, vx: Math.cos(a) * 2.1, vy: Math.sin(a) * 2.1, life: 1 });
    }
  }

  function step() {
    if (state !== "running") return;
    if (queue.length) dir = queue.shift();
    const head = { x: snake[0].x + dir.x, y: snake[0].y + dir.y };
    const hitWall = head.x < 0 || head.x >= GRID || head.y < 0 || head.y >= GRID;
    const ate = head.x === food.x && head.y === food.y;
    const bodyToCheck = ate ? snake : snake.slice(0, -1);
    const hitSelf = bodyToCheck.some((s) => s.x === head.x && s.y === head.y);
    if (hitWall || hitSelf) {
      state = "over";
      tone(140, 0.25, "sawtooth");
      setOverlay("over", "GAME OVER", "Final score: " + score + " (Best: " + best + "). Ready for another run?", "Play Again");
      draw();
      return;
    }
    snake.unshift(head);
    if (ate) {
      score += 10;
      level = Math.floor(score / 40) + 1;
      if (score > best) saveBest(score);
      spawnBurst((food.x + 0.5) * CELL, (food.y + 0.5) * CELL);
      food = freeCell();
      tone(520 + Math.min(level * 40, 280), 0.09, "triangle");
      updateHud();
    } else {
      snake.pop();
    }
    draw();
    scheduleTick();
  }

  function scheduleTick() {
    clearTimeout(tickTimer);
    if (state === "running") tickTimer = setTimeout(step, tickDelayMs());
  }

  function draw() {
    ctx.fillStyle = "#111615";
    ctx.fillRect(0, 0, cv.width, cv.height);
    ctx.strokeStyle = "#192220";
    ctx.lineWidth = 1;
    for (let i = 1; i < GRID; i++) {
      const p = i * CELL + 0.5;
      ctx.beginPath(); ctx.moveTo(p, 0); ctx.lineTo(p, cv.height); ctx.stroke();
      ctx.beginPath(); ctx.moveTo(0, p); ctx.lineTo(cv.width, p); ctx.stroke();
    }

    const fx = (food.x + 0.5) * CELL, fy = (food.y + 0.5) * CELL;
    ctx.fillStyle = "rgba(255, 107, 107, 0.22)";
    ctx.beginPath(); ctx.arc(fx, fy, CELL * 0.52, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = "#ff6b6b";
    ctx.beginPath(); ctx.arc(fx, fy, CELL * 0.34, 0, Math.PI * 2); ctx.fill();

    snake.forEach((seg, i) => {
      const pad = i === 0 ? 1.5 : 2.5;
      const ratio = 1 - i / Math.max(snake.length + 2, 6);
      ctx.fillStyle = i === 0 ? "#66e2bd" : "rgba(67, 197, 158, " + (0.45 + 0.45 * ratio).toFixed(2) + ")";
      ctx.beginPath();
      ctx.roundRect(seg.x * CELL + pad, seg.y * CELL + pad, CELL - pad * 2, CELL - pad * 2, 5);
      ctx.fill();
      if (i === 0) {
        ctx.fillStyle = "#0b1411";
        const ex = seg.x * CELL + CELL * 0.5 + dir.x * 3;
        const ey = seg.y * CELL + CELL * 0.5 + dir.y * 3;
        ctx.beginPath();
        ctx.arc(ex - (dir.y !== 0 ? 3 : 0), ey - (dir.x !== 0 ? 3 : 0), 1.8, 0, Math.PI * 2);
        ctx.arc(ex + (dir.y !== 0 ? 3 : 0), ey + (dir.x !== 0 ? 3 : 0), 1.8, 0, Math.PI * 2);
        ctx.fill();
      }
    });

    particles = particles.filter((p) => p.life > 0.05);
    for (const p of particles) {
      p.x += p.vx; p.y += p.vy; p.life *= 0.82;
      ctx.fillStyle = "rgba(67, 197, 158, " + p.life.toFixed(2) + ")";
      ctx.fillRect(p.x - 1.5, p.y - 1.5, 3, 3);
    }
  }

  function startOrResume() {
    if (state === "over" || state === "ready") {
      resetRound(true);
    } else if (state === "paused") {
      state = "running";
      setOverlay(null);
      bPause.textContent = "Pause";
      scheduleTick();
    }
  }

  function togglePause() {
    if (state === "running") {
      state = "paused";
      clearTimeout(tickTimer);
      bPause.textContent = "Resume";
      setOverlay("paused", "PAUSED", "Take a breather. Click Resume or press Space.", "Resume");
    } else if (state === "paused") {
      startOrResume();
    }
  }

  bStart.onclick = startOrResume;
  bOvGo.onclick = startOrResume;
  bPause.onclick = togglePause;
  bRestart.onclick = () => resetRound(true);
  bSound.onclick = () => {
    sfxOn = !sfxOn;
    bSound.textContent = "SFX: " + (sfxOn ? "On" : "Off");
  };
  bCoach.onclick = async () => {
    if (!window.unimlOS || !window.unimlOS.ask) return;
    bCoach.disabled = true;
    coachMsg.textContent = "Asking H100 CC coach…";
    try {
      const r = await window.unimlOS.ask(
        "I am playing Neon Snake (score " + score + ", best " + best + ", level " + level + "). Give one crisp 12-word arcade strategy tip or challenge.",
        { maxNew: 96, osMode: 2 }
      );
      coachMsg.textContent = "Coach: " + r.text.trim();
    } catch (e) {
      coachMsg.textContent = "Coach unavailable: " + (e.message || e);
    } finally {
      bCoach.disabled = false;
    }
  };

  const mapDir = { U: [0, -1], D: [0, 1], L: [-1, 0], R: [1, 0] };
  document.querySelectorAll(".dpad button").forEach((b) => {
    b.onclick = () => {
      const [dx, dy] = mapDir[b.dataset.dir];
      if (state === "ready") resetRound(true);
      queueDir(dx, dy);
    };
  });

  document.addEventListener("keydown", (e) => {
    const k = e.key;
    if (["ArrowUp", "ArrowDown", "ArrowLeft", "ArrowRight", " "].includes(k)) e.preventDefault();
    if (k === " ") {
      if (state === "ready" || state === "over") resetRound(true);
      else togglePause();
      return;
    }
    let next = null;
    if (k === "ArrowUp" || k === "w" || k === "W") next = [0, -1];
    else if (k === "ArrowDown" || k === "s" || k === "S") next = [0, 1];
    else if (k === "ArrowLeft" || k === "a" || k === "A") next = [-1, 0];
    else if (k === "ArrowRight" || k === "d" || k === "D") next = [1, 0];
    if (next) {
      if (state === "ready") {
        resetRound(true);
        if (next[0] !== -1) queueDir(next[0], next[1]);
      } else {
        queueDir(next[0], next[1]);
      }
    }
  });

  resetRound(false);
</script>
</body>
</html>`;

  const SYNTH_HTML = `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>
  * { box-sizing: border-box; }
  :root { --bg:#101413; --card:#171d1b; --line:#293530; --ink:#e9ebe7; --muted:#8c9892; --acc:#43c59e; }
  body {
    margin:0; height:100vh; overflow:hidden; display:flex; flex-direction:column; gap:8px; padding:10px 12px;
    background:var(--bg); color:var(--ink); font:13px/1.4 system-ui,-apple-system,sans-serif; user-select:none;
  }
  .panel {
    background:var(--card); border:1px solid var(--line); border-radius:10px; padding:8px 11px;
  }
  .controls { display:grid; grid-template-columns: repeat(5, minmax(0, 1fr)); gap:8px; align-items:center; flex-shrink:0; }
  .ctl { display:flex; flex-direction:column; gap:2px; font-size:11px; color:var(--muted); }
  .ctl select, .ctl input { width:100%; accent-color:var(--acc); background:#0d1110; color:var(--ink); border:1px solid var(--line); border-radius:6px; padding:4px; }
  .scope-row { display:flex; gap:10px; align-items:center; flex-shrink:0; }
  canvas { flex:1; height:64px; background:#0d1110; border:1px solid var(--line); border-radius:8px; }
  .chords { display:flex; gap:6px; flex-wrap:wrap; flex-shrink:0; }
  button {
    font:600 12px system-ui,sans-serif; padding:6px 10px; border-radius:7px;
    border:1px solid var(--line); background:#202925; color:var(--ink); cursor:pointer;
  }
  button.primary { background:var(--acc); border-color:var(--acc); color:#0c1411; }
  button.ai { background:#142821; border-color:#2d6150; color:#8be6c8; }
  button:disabled { opacity:0.5; cursor:default; }
  .kb-wrap {
    flex:1; min-height:0; position:relative; display:flex; gap:3px; padding:8px;
    background:#0d1110; border:1px solid var(--line); border-radius:10px;
  }
  .wkey {
    flex:1; background:linear-gradient(#f5f4ef, #dcd9cf); color:#191d1b; border:1px solid #96938a;
    border-radius:0 0 7px 7px; display:flex; flex-direction:column; justify-content:flex-end; align-items:center;
    padding-bottom:8px; font:600 11px ui-monospace,monospace; cursor:pointer; position:relative;
  }
  .wkey.active { background:linear-gradient(#79e3c4, #43c59e); color:#0b1411; }
  .wkey span.sub { font-size:10px; opacity:0.65; }
  .ai-bar { display:flex; gap:6px; align-items:center; flex-shrink:0; }
  .ai-bar input {
    flex:1; min-width:0; padding:6px 10px; border-radius:7px; border:1px solid var(--line);
    background:#0d1110; color:var(--ink); font:12px system-ui,sans-serif;
  }
  .seq { display:flex; gap:4px; align-items:center; flex-wrap:wrap; flex-shrink:0; min-height:24px; }
  .step {
    font:600 11px ui-monospace,monospace; padding:2px 7px; border-radius:999px;
    border:1px solid var(--line); background:#131a18; color:var(--muted);
  }
  .step.now { background:var(--acc); color:#0b1411; border-color:var(--acc); }
</style>
</head>
<body>
  <div class="panel controls">
    <label class="ctl">Waveform
      <select id="wave">
        <option value="sawtooth">Sawtooth</option>
        <option value="square">Square</option>
        <option value="triangle" selected>Triangle</option>
        <option value="sine">Sine</option>
      </select>
    </label>
    <label class="ctl">Filter Cutoff (<span id="cutV">2400</span> Hz)
      <input id="cutoff" type="range" min="250" max="6000" value="2400">
    </label>
    <label class="ctl">Release (<span id="relV">0.35</span> s)
      <input id="rel" type="range" min="0.08" max="1.4" step="0.02" value="0.35">
    </label>
    <label class="ctl">BPM (<span id="bpmV">116</span>)
      <input id="bpm" type="range" min="70" max="170" value="116">
    </label>
    <div style="display:flex;gap:5px;justify-content:flex-end">
      <button id="bPlaySeq" class="primary" type="button">Play Loop</button>
      <button id="bPanic" type="button">Stop</button>
    </div>
  </div>
  <div class="scope-row">
    <canvas id="scope" width="520" height="64"></canvas>
    <div class="chords">
      <button type="button" data-chord="C4,E4,G4,B4">Cmaj7</button>
      <button type="button" data-chord="A3,C4,E4,G4,B4">Am9</button>
      <button type="button" data-chord="F3,A3,C4,E4">Fmaj7</button>
      <button type="button" data-chord="G3,B3,D4,F4">G7</button>
    </div>
  </div>
  <div class="kb-wrap" id="kb"></div>
  <form class="panel ai-bar" id="aiForm">
    <input id="aiPrompt" type="text" value="Dreamy midnight synthwave arpeggio in A minor" placeholder="Describe a melody or riff for H100 CC AI Composer…">
    <button id="bCompose" class="ai" type="submit">AI Compose</button>
  </form>
  <div class="seq" id="seqView"></div>
<script>
  const NOTES = [
    ["C4",261.63,"A"],["C#4",277.18,"W"],["D4",293.66,"S"],["D#4",311.13,"E"],["E4",329.63,"D"],
    ["F4",349.23,"F"],["F#4",369.99,"T"],["G4",392.00,"G"],["G#4",415.30,"Y"],["A4",440.00,"H"],
    ["A#4",466.16,"U"],["B4",493.88,"J"],["C5",523.25,"K"],["D5",587.33,"L"],["E5",659.25,";"]
  ];
  const FREQ = Object.create(null);
  NOTES.forEach(([n, f]) => { FREQ[n] = f; });
  FREQ.A3 = 220.00; FREQ.F3 = 174.61; FREQ.G3 = 196.00; FREQ.B3 = 246.94;

  const kb = document.getElementById("kb"), scope = document.getElementById("scope"), sctx = scope.getContext("2d");
  const waveEl = document.getElementById("wave"), cutEl = document.getElementById("cutoff"), relEl = document.getElementById("rel"), bpmEl = document.getElementById("bpm");
  const cutV = document.getElementById("cutV"), relV = document.getElementById("relV"), bpmV = document.getElementById("bpmV");
  const seqView = document.getElementById("seqView"), aiPrompt = document.getElementById("aiPrompt"), bCompose = document.getElementById("bCompose");
  const bPlaySeq = document.getElementById("bPlaySeq"), bPanic = document.getElementById("bPanic");

  let actx = null, analyser = null, masterGain = null, filter = null;
  let seq = ["A4","C5","E5","G4","F4","A4","C5","E4"], seqIdx = 0, seqTimer = null, keyEls = new Map();

  function ensureAudio() {
    if (!actx) {
      actx = new (window.AudioContext || window.webkitAudioContext)();
      filter = actx.createBiquadFilter(); filter.type = "lowpass"; filter.frequency.value = Number(cutEl.value);
      masterGain = actx.createGain(); masterGain.gain.value = 0.25;
      analyser = actx.createAnalyser(); analyser.fftSize = 256;
      filter.connect(masterGain); masterGain.connect(analyser); analyser.connect(actx.destination);
      drawScope();
    }
    if (actx.state === "suspended") actx.resume();
  }

  function playNote(note, durSec) {
    const f = FREQ[note];
    if (!f) return;
    ensureAudio();
    const now = actx.currentTime;
    const osc = actx.createOscillator(), g = actx.createGain();
    osc.type = waveEl.value;
    osc.frequency.setValueAtTime(f, now);
    const rel = Number(relEl.value);
    g.gain.setValueAtTime(0.001, now);
    g.gain.linearRampToValueAtTime(0.75, now + 0.015);
    g.gain.exponentialRampToValueAtTime(0.001, now + (durSec || 0.2) + rel);
    osc.connect(g); g.connect(filter);
    osc.start(now); osc.stop(now + (durSec || 0.2) + rel + 0.03);
    const k = keyEls.get(note);
    if (k) { k.classList.add("active"); setTimeout(() => k.classList.remove("active"), 180); }
  }

  function drawScope() {
    requestAnimationFrame(drawScope);
    sctx.fillStyle = "#0d1110"; sctx.fillRect(0, 0, scope.width, scope.height);
    if (!analyser) return;
    const buf = new Uint8Array(analyser.frequencyBinCount);
    analyser.getByteTimeDomainData(buf);
    sctx.strokeStyle = "#43c59e"; sctx.lineWidth = 2; sctx.beginPath();
    for (let i = 0; i < buf.length; i++) {
      const x = (i / (buf.length - 1)) * scope.width, y = (buf[i] / 255) * scope.height;
      if (i === 0) sctx.moveTo(x, y); else sctx.lineTo(x, y);
    }
    sctx.stroke();
  }

  function renderSeq() {
    seqView.replaceChildren(...seq.map((n, i) => {
      const sp = document.createElement("span");
      sp.className = "step" + (seqTimer && i === (seqIdx + seq.length - 1) % seq.length ? " now" : "");
      sp.textContent = n;
      return sp;
    }));
  }

  function stopLoop() {
    clearInterval(seqTimer); seqTimer = null;
    bPlaySeq.textContent = "Play Loop";
    renderSeq();
  }

  function startLoop() {
    ensureAudio();
    stopLoop();
    const stepMs = Math.round((60 / Number(bpmEl.value)) * 500);
    bPlaySeq.textContent = "Pause Loop";
    seqTimer = setInterval(() => {
      const n = seq[seqIdx % seq.length];
      seqIdx = (seqIdx + 1) % seq.length;
      playNote(n, stepMs / 1200);
      renderSeq();
    }, stepMs);
  }

  NOTES.forEach(([note, _f, bind]) => {
    const b = document.createElement("button");
    b.type = "button";
    b.className = "wkey";
    b.innerHTML = "<span>" + note + "</span><span class='sub'>" + bind + "</span>";
    b.onpointerdown = () => playNote(note, 0.25);
    kb.appendChild(b);
    keyEls.set(note, b);
  });

  document.querySelectorAll("[data-chord]").forEach((btn) => {
    btn.onclick = () => btn.dataset.chord.split(",").forEach((n, idx) => setTimeout(() => playNote(n, 0.45), idx * 25));
  });

  cutEl.oninput = () => { cutV.textContent = cutEl.value; if (filter) filter.frequency.value = Number(cutEl.value); };
  relEl.oninput = () => { relV.textContent = relEl.value; };
  bpmEl.oninput = () => { bpmV.textContent = bpmEl.value; if (seqTimer) startLoop(); };
  bPlaySeq.onclick = () => seqTimer ? stopLoop() : startLoop();
  bPanic.onclick = stopLoop;

  document.addEventListener("keydown", (e) => {
    if (document.activeElement === aiPrompt) return;
    const hit = NOTES.find((n) => n[2] === e.key.toUpperCase() || n[2] === e.key);
    if (hit && !e.repeat) playNote(hit[0], 0.25);
  });

  document.getElementById("aiForm").onsubmit = async (e) => {
    e.preventDefault();
    const prompt = aiPrompt.value.trim();
    if (!prompt || !window.unimlOS || !window.unimlOS.ask) return;
    bCompose.disabled = true; bCompose.textContent = "Composing…";
    try {
      const r = await window.unimlOS.ask(
        "Compose an 8-note melody for: " + prompt + ". Reply ONLY with 8 space-separated note names using C4,C#4,D4,E4,F4,G4,A4,B4,C5,D5,E5 (example: A4 C5 E5 G4 A4 E4 F4 D4).",
        { maxNew: 64, osMode: 2 }
      );
      const tokens = r.text.toUpperCase().match(/[A-G]#?[3-5]/g) || [];
      const valid = tokens.filter((t) => FREQ[t]).slice(0, 12);
      if (valid.length >= 4) {
        seq = valid; seqIdx = 0; startLoop();
      }
    } finally {
      bCompose.disabled = false; bCompose.textContent = "AI Compose";
    }
  };

  renderSeq();
</script>
</body>
</html>`;

  const NOTES_HTML = `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>
  * { box-sizing: border-box; }
  body {
    margin: 0; font: 13px/1.5 system-ui, -apple-system, sans-serif; background: #141917; color: #e9ebe7;
    padding: 10px 12px; display: flex; flex-direction: column; height: 100vh; gap: 8px; overflow: hidden;
  }
  .bar { display: flex; gap: 6px; flex-wrap: wrap; align-items: center; flex-shrink: 0; }
  select, input {
    padding: 6px 8px; border-radius: 7px; border: 1px solid #2b3632; background: #0d1110;
    color: #e9ebe7; font: 12px system-ui, sans-serif;
  }
  button {
    font: 600 12px system-ui, sans-serif; padding: 6px 10px; border-radius: 7px;
    border: 1px solid #2b3632; background: #202825; color: #e9ebe7; cursor: pointer;
  }
  button.primary { background: #43c59e; border-color: #43c59e; color: #0c1411; }
  button.ai { background: #152b23; border-color: #2f6653; color: #8be6c8; }
  button:disabled { opacity: 0.45; cursor: default; }
  .split { display: grid; grid-template-columns: 1fr 1fr; gap: 10px; flex: 1; min-height: 0; }
  @media (max-width: 560px) { .split { grid-template-columns: 1fr; } }
  .pane { display: flex; flex-direction: column; gap: 4px; min-height: 0; }
  .pane label { font: 600 11px ui-monospace, monospace; text-transform: uppercase; color: #8c9892; }
  textarea, pre {
    flex: 1; margin: 0; padding: 10px; border-radius: 8px; border: 1px solid #2b3632;
    background: #0d1110; color: #e9ebe7; font: 13px/1.5 ui-monospace, monospace; resize: none; overflow: auto; white-space: pre-wrap;
  }
  .status { font: 11px ui-monospace, monospace; color: #8c9892; flex-shrink: 0; }
</style>
</head>
<body>
  <div class="bar">
    <select id="fileSel" title="Workspace file in /home/user"></select>
    <button id="bSave" class="primary" type="button">Save File</button>
    <button id="bNew" type="button">+ New</button>
    <button id="bRewrite" class="ai" type="button">Rewrite</button>
    <button id="bSummarize" class="ai" type="button">Summarize</button>
    <button id="bTasks" class="ai" type="button">Tasks</button>
    <button id="bMakeApp" class="ai" type="button">Make App</button>
  </div>
  <div class="bar">
    <input id="custom" type="text" placeholder="Custom AI instruction over this note…" style="flex:1;min-width:140px">
    <button id="bAsk" type="button">Ask unimlOS</button>
  </div>
  <div class="split">
    <div class="pane">
      <label for="notes">Editor (/home/user)</label>
      <textarea id="notes" spellcheck="false"></textarea>
    </div>
    <div class="pane">
      <label>Attested Output (window.unimlOS.ask)</label>
      <pre id="out">Edit workspace files or click Rewrite, Summarize, Tasks, or Make App.</pre>
    </div>
  </div>
  <div class="status" id="st">Loading workspace notes…</div>
<script>
  const fileSel = document.getElementById("fileSel"), notes = document.getElementById("notes");
  const out = document.getElementById("out"), st = document.getElementById("st"), custom = document.getElementById("custom");
  const bSave = document.getElementById("bSave"), bNew = document.getElementById("bNew");
  const bRewrite = document.getElementById("bRewrite"), bSummarize = document.getElementById("bSummarize");
  const bTasks = document.getElementById("bTasks"), bMakeApp = document.getElementById("bMakeApp"), bAsk = document.getElementById("bAsk");
  const aiBtns = [bRewrite, bSummarize, bTasks, bMakeApp, bAsk];
  let currentPath = "/home/user/welcome.md";

  async function refreshList(selectPath) {
    if (!window.unimlOS || !window.unimlOS.fs) return;
    const items = await window.unimlOS.fs.list("/home/user");
    const editable = items.filter((it) => !it.isDir && !it.path.endsWith(".html"));
    fileSel.replaceChildren(...editable.map((it) => {
      const o = document.createElement("option");
      o.value = it.path; o.textContent = it.path.replace("/home/user/", "~/");
      return o;
    }));
    if (selectPath && editable.some((it) => it.path === selectPath)) currentPath = selectPath;
    else if (editable.length && !editable.some((it) => it.path === currentPath)) currentPath = editable[0].path;
    fileSel.value = currentPath;
    await loadCurrent();
  }

  async function loadCurrent() {
    try {
      const data = await window.unimlOS.fs.read(currentPath);
      notes.value = data.content || "";
      st.textContent = "Opened " + currentPath + " (" + notes.value.length + " chars)";
    } catch (err) {
      st.textContent = "Load failed: " + (err.message || err);
    }
  }

  bSave.onclick = async () => {
    await window.unimlOS.fs.write(currentPath, notes.value);
    st.textContent = "Saved " + currentPath + " locally in attested parent workspace";
  };

  bNew.onclick = async () => {
    const slug = "note-" + Date.now().toString(36).slice(-4) + ".md";
    const next = "/home/user/notes/" + slug;
    await window.unimlOS.fs.write(next, "# New Note\\n\\n");
    await refreshList(next);
  };

  fileSel.onchange = () => { currentPath = fileSel.value; loadCurrent(); };

  async function runAction(instruction) {
    const src = notes.value.trim();
    const prompt = src ? instruction + "\\n\\nFile (" + currentPath + "):\\n" + src : instruction;
    aiBtns.forEach((b) => { b.disabled = true; });
    st.textContent = "Running HPKE-sealed window.unimlOS.ask() on H100 CC…";
    try {
      const res = await window.unimlOS.ask(prompt, { maxNew: 512, osMode: 2 });
      out.textContent = res.text;
      st.textContent = "Verified reply · " + (res.pace || "");
    } catch (err) {
      out.textContent = "Error: " + (err.message || err);
      st.textContent = "Syscall failed";
    } finally {
      aiBtns.forEach((b) => { b.disabled = false; });
    }
  }

  bRewrite.onclick = () => runAction("Rewrite this text clearly and concisely:");
  bSummarize.onclick = () => runAction("Summarize key takeaways in 4 bullets:");
  bTasks.onclick = () => runAction("Extract concrete action items as a checklist:");
  bAsk.onclick = () => { if (custom.value.trim()) runAction(custom.value.trim()); };
  bMakeApp.onclick = async () => {
    const src = notes.value.trim();
    if (!src) return;
    st.textContent = "Materializing note into an interactive GUI app window…";
    await window.unimlOS.openApp(
      "Build an interactive HTML5 app based on this workspace document (" + currentPath + "):\\n\\n" + src.slice(0, 2200),
      currentPath.split("/").pop() + " App"
    );
  };

  refreshList(currentPath);
</script>
</body>
</html>`;

  const FILES_HTML = `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>
  * { box-sizing: border-box; }
  body {
    margin:0; height:100vh; overflow:hidden; display:flex; flex-direction:column; gap:8px; padding:10px 12px;
    background:#121716; color:#e9ebe7; font:13px/1.4 system-ui,-apple-system,sans-serif;
  }
  .top { display:flex; gap:6px; align-items:center; flex-wrap:wrap; flex-shrink:0; }
  .top input {
    flex:1; min-width:140px; padding:6px 9px; border-radius:7px; border:1px solid #2b3632;
    background:#0c100f; color:#e9ebe7; font:12px ui-monospace,monospace;
  }
  button {
    font:600 12px system-ui,sans-serif; padding:6px 10px; border-radius:7px;
    border:1px solid #2b3632; background:#1f2724; color:#e9ebe7; cursor:pointer;
  }
  button.primary { background:#43c59e; border-color:#43c59e; color:#0c1411; }
  button.ai { background:#142821; border-color:#2d6150; color:#8be6c8; }
  button.danger { border-color:#5b2d2d; color:#f2a6a6; }
  .main { display:grid; grid-template-columns:230px 1fr; gap:10px; flex:1; min-height:0; }
  .list {
    border:1px solid #2b3632; border-radius:9px; background:#0d1110; overflow:auto; padding:6px;
    display:flex; flex-direction:column; gap:4px;
  }
  .entry {
    display:flex; align-items:center; justify-content:space-between; gap:6px; padding:6px 8px;
    border-radius:7px; cursor:pointer; font:12px ui-monospace,monospace; color:#c8d0cc;
  }
  .entry:hover { background:#18201d; }
  .entry.active { background:#1b332b; color:#e9ebe7; border:1px solid #2f6653; }
  .entry small { color:#7f8c86; font-size:10px; }
  .editor-wrap { display:flex; flex-direction:column; gap:6px; min-height:0; }
  textarea {
    flex:1; padding:10px; border-radius:9px; border:1px solid #2b3632; background:#0d1110;
    color:#e9ebe7; font:12.5px/1.5 ui-monospace,monospace; resize:none;
  }
  .actions { display:flex; gap:6px; flex-wrap:wrap; align-items:center; flex-shrink:0; }
  .status { font:11px ui-monospace,monospace; color:#8c9892; }
</style>
</head>
<body>
  <div class="top">
    <input id="newName" type="text" placeholder="/home/user/scratch.txt">
    <button id="bCreate" type="button">+ New File</button>
    <button id="bRefresh" type="button">Refresh</button>
  </div>
  <div class="main">
    <div id="fileList" class="list"></div>
    <div class="editor-wrap">
      <textarea id="content" spellcheck="false"></textarea>
      <div class="actions">
        <button id="bSave" class="primary" type="button">Save</button>
        <button id="bAsk" class="ai" type="button">Ask AI</button>
        <button id="bBuildApp" class="ai" type="button">Build App from File</button>
        <button id="bDel" class="danger" type="button">Delete</button>
        <span id="st" class="status">Ready</span>
      </div>
    </div>
  </div>
<script>
  const fileList = document.getElementById("fileList"), content = document.getElementById("content");
  const newName = document.getElementById("newName"), st = document.getElementById("st");
  const bCreate = document.getElementById("bCreate"), bRefresh = document.getElementById("bRefresh");
  const bSave = document.getElementById("bSave"), bAsk = document.getElementById("bAsk");
  const bBuildApp = document.getElementById("bBuildApp"), bDel = document.getElementById("bDel");
  let files = [], activePath = "/home/user/welcome.md";

  async function loadList(pick) {
    files = await window.unimlOS.fs.list("/home/user");
    if (pick && files.some((f) => f.path === pick)) activePath = pick;
    else if (files.length && !files.some((f) => f.path === activePath)) activePath = files[0].path;
    fileList.replaceChildren(...files.map((f) => {
      const d = document.createElement("div");
      d.className = "entry" + (f.path === activePath ? " active" : "");
      const name = document.createElement("span");
      name.textContent = f.path.replace("/home/user/", "~/");
      const meta = document.createElement("small");
      meta.textContent = f.size + "B";
      d.append(name, meta);
      d.onclick = () => openFile(f.path);
      return d;
    }));
    if (activePath && files.some((f) => f.path === activePath)) await openFile(activePath);
  }

  async function openFile(p) {
    activePath = p;
    const res = await window.unimlOS.fs.read(p);
    content.value = res.content || "";
    st.textContent = p + " (" + content.value.length + " chars)";
    fileList.querySelectorAll(".entry").forEach((el, idx) => {
      if (files[idx]) el.classList.toggle("active", files[idx].path === activePath);
    });
  }

  bCreate.onclick = async () => {
    const p = newName.value.trim() || ("/home/user/file-" + Date.now().toString(36).slice(-4) + ".txt");
    await window.unimlOS.fs.write(p, "");
    newName.value = "";
    await loadList(p);
  };
  bRefresh.onclick = () => loadList(activePath);
  bSave.onclick = async () => {
    if (!activePath) return;
    await window.unimlOS.fs.write(activePath, content.value);
    await loadList(activePath);
    st.textContent = "Saved " + activePath;
  };
  bDel.onclick = async () => {
    if (!activePath) return;
    await window.unimlOS.fs.rm(activePath);
    activePath = "";
    content.value = "";
    await loadList();
  };
  bAsk.onclick = async () => {
    if (!activePath) return;
    st.textContent = "Asking attested Assistant about " + activePath + "…";
    const r = await window.unimlOS.ask("Analyze and summarize " + activePath + ":\\n\\n" + content.value.slice(0, 2600), { maxNew: 384, osMode: 2 });
    st.textContent = r.text.slice(0, 140);
  };
  bBuildApp.onclick = async () => {
    if (!activePath) return;
    await window.unimlOS.openApp(
      "Create a rich interactive HTML5 dashboard or visualizer app populated with this exact file (" + activePath + "):\\n\\n" + content.value.slice(0, 2400),
      activePath.split("/").pop()
    );
  };

  loadList(activePath);
</script>
</body>
</html>`;

  const CATALOG = {
    snake: {
      id: "snake",
      title: "Neon Snake",
      width: 720,
      height: 580,
      html: SNAKE_HTML,
      storageScope: "flagship-snake",
      aiRebuildPrompt: "Build a playable Retro Snake arcade game inside a flex column HUD+canvas+footer layout (no fixed overlays) with score, persistent high score, speed levels, pause/restart, and arrow/WASD + on-screen buttons.",
    },
    synth: {
      id: "synth",
      title: "Neural Synth",
      width: 760,
      height: 520,
      html: SYNTH_HTML,
      storageScope: "flagship-synth",
      aiRebuildPrompt: "Build an interactive polyphonic WebAudio synthesizer with piano keyboard, waveform selector, filter cutoff, release slider, live oscilloscope canvas, and chord pads.",
    },
    notes: {
      id: "notes",
      title: "AI Notes & Writer",
      width: 760,
      height: 520,
      html: NOTES_HTML,
      storageScope: "flagship-notes",
      trustedFs: true,
    },
    files: {
      id: "files",
      title: "Neural Files (/home/user)",
      width: 760,
      height: 520,
      html: FILES_HTML,
      storageScope: "flagship-files",
      trustedFs: true,
    },
  };

  scope.UnimlOsApps = {
    CATALOG,
    SNAKE_HTML,
    SYNTH_HTML,
    NOTES_HTML,
    FILES_HTML,
  };
})(typeof window !== "undefined" ? window : globalThis);
