/* Illustrations from Figure 1. No network access or numerical solver required. */
(() => {
  "use strict";
  const byId = id => document.getElementById(id);
  const data = window.kerrModels;
  if (!data) {
    byId("data-error").hidden = false;
    document.querySelectorAll("input,button").forEach(el => { el.disabled = true; });
    return;
  }
  const { regular, limit, shells } = data;
  const svg = (parent, tag, attrs, value = "") => {
    const node = document.createElementNS("http://www.w3.org/2000/svg", tag);
    for (const [k,v] of Object.entries(attrs)) node.setAttribute(k, v);
    node.textContent = value;
    parent.append(node);
    return node;
  };
  const path = (parent, points, stroke, width, dash = "") =>
    svg(parent, "polyline", {points:points.map(p => p.join(",")).join(" "),
      stroke, fill:"none", "stroke-width":width, "stroke-dasharray":dash || "none",
      "stroke-linecap":"round", "stroke-linejoin":"round"});
  const label = (parent, x, y, value, anchor="middle", fill="#cde3e5", size=15) =>
    svg(parent,"text",{x, y, "text-anchor":anchor, fill, "font-size":size},value);
  const dot = (parent, x, y, r, fill, stroke) =>
    svg(parent, "circle", {cx:x,cy:y,r,fill,stroke,"stroke-width":2});
  const move = (node,x,y) => node.setAttribute("transform","translate("+x+" "+y+")");
  const write = (id,value) => { byId(id).textContent = value; };
  const format = (n,places) => n.toFixed(places).replace("-", "−");
  function bind(input, chart, attribute, update, fromPoint) {
    const buttons = document.querySelectorAll("button[data-"+attribute+"]");
    const redraw = () => {
      const current = Number(input.value);
      input.style.setProperty("--pos", 100*(current-input.min)/(input.max-input.min)+"%");
      buttons.forEach(b => b.setAttribute("aria-pressed", Number(b.dataset[attribute]) === current));
      update(current);
    };
    const set = n => { input.value = String(n); redraw(); };
    input.addEventListener("input", redraw);
    buttons.forEach(b => b.addEventListener("click", () => set(b.dataset[attribute])));
    const point = e => {
      const xy = new DOMPoint(e.clientX, e.clientY).matrixTransform(chart.getScreenCTM().inverse());
      set(fromPoint(xy.x));
    };
    chart.addEventListener("pointerdown", e => {
      if (e.button === 0) { chart.setPointerCapture(e.pointerId); point(e); }
    });
    chart.addEventListener("pointermove", e => {
      if (chart.hasPointerCapture(e.pointerId)) point(e);
    });
    redraw();
  }

  // The color scale maps p/(epsilon+p) from 0 to 1. Its closed form stays
  // finite at the limiting center, where p/epsilon itself diverges.
  const heat = byId("heat");
  const colors = [[22,101,119],[40,165,161],[163,223,186],[255,197,107],[255,119,70],[255,241,199]];
  const stops = Array.from({length:51}, (_,i) => svg(heat,"stop",{offset:i/50}));
  function sphere(c) {
    const h = Math.sqrt(1-2*c), scale = .34/c;
    byId("ball").setAttribute("transform","translate(125 122) scale("+scale+")");
    move(byId("radius-label"),125+58*scale,112);
    stops.forEach((s,i) => {
      const f = (Math.sqrt(1-2*c*(i/50)**2)-h)/(2*h);
      const u = Math.min(1,Math.max(0,f))*(colors.length-1);
      const j = Math.min(colors.length-2,Math.floor(u));
      const rgb = colors[j].map((v,k) => Math.round(v+(colors[j+1][k]-v)*(u-j)));
      s.setAttribute("stop-color","rgb("+rgb.join(",")+")");
    });
  }

  const gap = byId("gap");
  const x = c => 49+245*(c-.34)/(4/9-.34);
  const y = p => 201-165*Math.log(p/2)/Math.log(30);
  const spin = row => [x(row[0]),y(100*(row[3]-1))];
  for (const p of [2,5,10,20,50]) {
    path(gap, [[49,y(p)],[294,y(p)]],"#42616a",1);
    label(gap,41,y(p)+5,p+"%","end");
  }
  for (const c of [.34,.375,.42,4/9]) {
    const tag = c === .375 ? "3/8" : c === 4/9 ? "4/9" : format(c,2);
    path(gap,[[x(c),32],[x(c),204]],"#42616a",1,"3 5");
    label(gap,x(c),225,tag);
  }
  label(gap,294,19,"M/R","end","#b3d4d7",14);
  path(gap,[[49,spin(limit)[1]],spin(limit)],"#ebb581",1.3,"6 4");
  path(gap,[...regular,limit].map(spin),"#97ece0",3);
  const gapLine = path(gap,[[0,0],[0,0]],"#ffc285",1.3,"3 4");
  const marker = svg(gap,"g",{});
  dot(marker,0,0,12,"#ffc28533","none");
  const dotQ = dot(marker,0,0,6,"#ffc285","#112d38");
  dot(gap,...spin(limit),4.3,"#112d38","#97ece0");
  const compact = byId("compact");
  function showModel(index) {
    const end = index === regular.length;
    const row = end ? limit : regular[index];
    const [c,I,L,Q,sp,sm] = row;
    const [cx,cy] = spin(row);
    const tag = end ? "4/9 limit" : format(c,3);
    const h = Math.sqrt(1-2*c);
    const pc = end ? "∞" : Number(((1-h)/(3*h-1)).toPrecision(5)).toString();
    const excess = format(100*(Q-1),4)+"%";
    compact.setAttribute("aria-valuetext",tag+", excess "+excess);
    gapLine.setAttribute("points",cx+",201 "+cx+","+cy);
    move(marker,cx,cy);
    dotQ.setAttribute("fill",end ? "#112d38" : "#ffc285");
    dotQ.setAttribute("stroke",end ? "#ffc285" : "#112d38");
    sphere(c);
    write("sphere-title","Pressure inside the uniform sphere at compactness "+tag);
    write("radius",format(1/c,3)+" M");
    write("compact-value",tag);
    write("state",end ? "Limiting sphere" : "Regular star");
    write("excess","+"+excess);
    write("pressure",pc);
    write("quad",format(Q,5));
    write("inertia",format(I,5));
    write("tide",format(L,5));
    write("static",format(sp,5));
    write("irrot",format(sm,5));
    write("finding",end
      ? "No regular star reaches this point. Along this sequence the central pressure diverges, while the quadrupole stays above Kerr’s."
      : c > .375
        ? "The central pressure now exceeds the energy density. The 5% bound no longer applies. The sharp mean-density bound still does."
        : c === .375
          ? "Here the central pressure equals the energy density. A little more compression takes the model beyond that restriction."
          : "Pressure is below energy density everywhere. The 5% bound applies here, and the actual excess is larger.");
  }
  bind(compact,gap,"index",showModel,px => {
    const c = .34+(px-49)/245*(4/9-.34);
    return c > (.444+4/9)/2 ? regular.length : Math.round((c-.34)*1000);
  });

  // Limiting enclosed mass is constant outside the tabulated matter interval.
  const chart = byId("constraint-chart");
  const sx = r => 54+(r-1.96)/.12*516;
  const sy = m => 239-216*m;
  const ink = "#475f66", rule = "#d4dfdf";
  const strokes = ["#006575","#ad451c","#62428d"];
  for (const m of [0,.25,.5,.75,1]) {
    path(chart,[[54,sy(m)],[570,sy(m)]],rule,1);
    label(chart,44,sy(m)+5,100*m+"%","end",ink,16);
  }
  for (let i=0; i<=6; i++) {
    const r = 1.96+.02*i;
    path(chart,[[sx(r),23],[sx(r),239]],rule,1,"3 3");
    label(chart,sx(r),264,format(r,2),"middle",ink,16);
  }
  shells.forEach((curve,k) => {
    path(chart,curve.map(([r,m]) => [sx(r),sy(m)]),strokes[k],3.1,["","7 5","2 5"][k]);
    dot(chart,sx(curve[0][0]),sy(0),4.5,"#fff",strokes[k]);
    dot(chart,sx(curve[curve.length-1][0]),sy(1),4.5,strokes[k],strokes[k]);
  });
  const cursor = path(chart,[[0,16],[0,242]],ink,1.7);
  const dots = strokes.map(color => dot(chart,0,0,6,color,"white"));
  function mass(curve,r) {
    if (r <= curve[0][0]) return 0;
    const n = curve.findIndex(p => p[0] >= r);
    if (n < 0) return 1;
    const [a,u] = curve[n-1], [b,v] = curve[n];
    return u+(v-u)*(r-a)/(b-a);
  }
  const shell = byId("shell");
  function showMass(index) {
    const r = index/1000;
    const values = shells.map(curve => mass(curve,r));
    write("shell-value",format(r,3));
    shell.setAttribute("aria-valuetext",format(r,3)+" mass units");
    move(cursor,sx(r),0);
    values.forEach((m,k) => {
      write("mass"+k,format(100*m,2)+"%");
      move(dots[k],sx(r),sy(m));
      dots[k].style.display = m === 0 || m === 1 ? "none" : "";
    });
    const spread = 100*(Math.max(...values)-Math.min(...values));
    write("chart-reading",spread === 0
      ? (values[0] === 0 ? "This radius is inside the inner edges of all three shells." : "This radius encloses all the mass in every limiting profile.")
      : "At this radius the largest and smallest enclosed mass fractions differ by "+format(spread,2)+" percentage points.");
  }
  bind(shell,chart,"shell",showMass,px => Math.round(1960+120*(px-54)/516));
})();

/* Evolvion guide interface */
;(() => {
  if (typeof document === 'undefined' || !document.currentScript || document.getElementById('evg-assets')) return
  const css = document.createElement('link'), js = document.createElement('script')
  css.id = 'evg-assets'
  css.rel = 'stylesheet'
  css.href = 'guide/evolvion.css?v=b628a79930ad'
  js.src = 'guide/evolvion.js?v=b628a79930ad'
  document.head.append(css, js)
})()
/* End Evolvion guide interface */
