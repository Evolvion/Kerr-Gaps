/* This page reads the source included in the HTML. Verification uses Lean. */
(() => {
  'use strict';
  const $ = id => document.getElementById(id);
  const modules = [...document.querySelectorAll('details.module')];
  const query = $('query'), matches = $('matches');
  let toastTimer;
  function show(message) {
    $('copy-status').textContent = message;
    $('copy-status').hidden = false;
    clearTimeout(toastTimer);
    toastTimer = setTimeout(()=>{$('copy-status').hidden = true;},2800);
  }
  // Number and highlight the lines only for modules the reader opens.
  const source = new Map(modules.map(section => [section,section.querySelector('code').textContent]));
  const keyword = /\b(import|theorem|lemma|def|structure|namespace|variable|noncomputable|open|end|where|by|have|let|obtain|show|from|apply|exact|if|then|else|calc|fun|intro|at|using|with|in|do|private)\b/g;
  function text(parent, tag, value) {
    const node=document.createElement(tag);
    node.textContent=value;
    parent.append(node);
    return node;
  }
  function numberLines(section) {
    if (section.dataset.ready) return;
    const block=document.createDocumentFragment();
    let comment=false;
    source.get(section).replace(/\n$/,'').split('\n').forEach((raw,i) => {
      const row = text(block, 'span', '');
      row.className='line';
      row.id=section.id+'-L'+(i+1);
      const link=text(row,'a',String(i+1));
      link.tabIndex=-1;
      link.href='#'+row.id;
      link.setAttribute('aria-label','Line '+(i+1));
      const code=text(row,'span','');
      if(comment || raw.trimStart().startsWith('/-')){
        text(code,'em',raw);
        comment=!raw.includes('-/');
      } else {
        const pos=raw.indexOf('--');
        const plain=pos<0 ? raw : raw.slice(0,pos);
        let cursor=0;
        for(const m of plain.matchAll(keyword)){
          code.append(plain.slice(cursor,m.index));
          text(code,'b',m[0]);
          cursor=m.index+m[0].length;
        }
        code.append(plain.slice(cursor));
        if(pos>=0) text(code,'em',raw.slice(pos));
      }
    });
    section.querySelector('code').replaceChildren(block);
    section.dataset.ready='true';
  }
  function search() {
    const term = query.value.toLowerCase().trim().replace(/\s+/g,'_');
    matches.replaceChildren();
    let hits = 0;
    for (const section of modules) {
      const defs = [...section.querySelectorAll('option[value]')].filter(o=>o.value);
      const title = section.querySelector('summary').textContent.toLowerCase().replace(/\s+/g,'_');
      const list = term ? defs.filter(o => o.textContent.toLowerCase().includes(term)) : [];
      section.hidden = !!term && !title.includes(term) && !list.length;
      if (!section.hidden) hits++;
      for (const option of list) {
        const a = document.createElement('a');
        a.href = '#'+option.value;
        a.textContent = section.id+' · '+option.textContent;
        matches.append(a);
      }
    }
    const count = matches.childElementCount;
    matches.hidden = !count;
    $('result').hidden = !term;
    $('result').textContent = !hits ? 'No matching modules or declarations. Try a shorter name.' :
      hits+' matching '+(hits===1?'module':'modules')+' · '+count+' '+(count===1?'declaration':'declarations');
  }
  query.oninput = search;
  query.onkeydown = e => {
    if (e.key==='Escape') {query.value=''; search();}
    if (e.key==='Enter') {
      const first=matches.firstElementChild || modules.find(d=>!d.hidden);
      if (first) location.hash=first.hash || first.id;
    }
  };
  function reveal() {
    const id=location.hash.slice(1);
    document.querySelector('.line.current')?.classList.remove('current');
    const candidate=$(id.replace(/-L\d+$/,''));
    if(!candidate?.classList.contains('module')) return;
    numberLines(candidate);
    const target=$(id), section=target?.closest('.module');
    if(!section) return;
    if (query.value) { query.value=''; search(); }
    section.open=true;
    const select=section.querySelector('select');
    if (target===section) {
      select.value='';
      section.querySelector('pre').scrollTo(0,0);
      section.scrollIntoView({block:'start'});
    } else {
      target.classList.add('current');
      select.value=[...select.options].some(o=>o.value===id)?id:'';
      const pre=section.querySelector('pre');
      section.scrollIntoView({block:'start'});
      pre.scrollTop += target.getBoundingClientRect().top-pre.getBoundingClientRect().top-54;
      pre.scrollLeft = 0;
      if (target.getBoundingClientRect().top>innerHeight*.72) {
        pre.scrollIntoView({block:'center'});
      }
    }
  }
  for(const section of modules) {
    section.addEventListener('toggle',()=>{ if(section.open) numberLines(section); });
    section.querySelector('select').onchange = e => {
      if(e.target.value) {
        if (location.hash==='#'+e.target.value) reveal();
        else location.hash=e.target.value;
      }
    };
  }
  document.addEventListener('click',e=>{
    const a=e.target.closest('a[href^="#"]');
    const section=a && $(a.hash.slice(1).replace(/-L\d+$/,''));
    if(!section?.classList.contains('module')) return;
    numberLines(section);
    if(a.hash===location.hash) {
      e.preventDefault(); reveal();
    }
  });
  for(const button of document.querySelectorAll('button.copy')) {
    button.addEventListener('click', async () => {
      const section=button.closest('.module');
      const text=section ? source.get(section) :
        $('commands').textContent;
      try {
        await navigator.clipboard.writeText(text);
        show(section ? section.id+'.lean copied.' : 'Commands copied.');
      } catch {
        const area=document.createElement('textarea');
        area.setAttribute('readonly','');
        area.value=text;
        area.style.cssText='position:fixed;left:2px;top:2px;opacity:0';
        document.body.append(area);
        area.select();
        let copied=false;
        try {copied=document.execCommand('copy');} catch {copied=false;}
        area.remove();
        button.focus({preventScroll:true});
        show(copied ? 'Copied.' : 'Select the text to copy it manually.');
      }
    });
  }
  window.addEventListener('hashchange',reveal);
  window.addEventListener('load',()=>requestAnimationFrame(reveal));
  search(); reveal();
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
