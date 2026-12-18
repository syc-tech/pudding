"use strict";
const $ = s => document.querySelector(s);
const view = $("#view");
let ws, tab = "home", groupId, moduleId, lastQuery = "", version = 0;
const node = (tag, text, cls) => {
  const e = document.createElement(tag);
  if (text !== undefined) e.textContent = text;
  if (cls) e.className = cls;
  return e;
};
const add = (p, t, text, cls) => p.appendChild(node(t,text,cls));
function button(p,text,fn,cls) {
  const b=add(p,"button",text,cls); b.type="button";
  b.onclick=async()=>{ b.disabled=true; try { await fn(); } catch(e){notice(e.message);} finally{b.disabled=false;} };
  return b;
}
const short = id => id.slice(0,12);
const account=sessionStorage.getItem("pudding-cups-account");
const memberNames=new Map();
function labelMember(el){
  const id=el.dataset.member, name=memberNames.get(id);
  el.textContent=name?name+" · "+short(id):short(id);
  el.title=id;
}
function member(p,id){
  const el=add(p,"span");el.dataset.member=id;labelMember(el);return el;
}
function members(p,ids){
  ids.forEach((id,i)=>{if(i)p.append(", ");member(p,id);});
}
async function loadNames(){
  const {items}=await api("profiles");
  for(const p of items)memberNames.set(p.id,p.name);
  document.querySelectorAll("[data-member]").forEach(labelMember);
}
function waiting(p,g,e,action){
  const missing=g.members.filter(id=>!e.signers.includes(id));
  if(!missing.length)return;
  const line=add(p,"p","Waiting for ","meta");members(line,missing);line.append(" to "+action+".");
}
const notice = msg => {$("#notice").textContent=msg;};
async function api(op, data={}) {
  if(["subcup","append","approve","create","join","compact","publish-profile"].includes(op)){data={op_name:op,args:data};op="stage";}
  const res=await fetch("/node/events",{method:"POST",headers:{"Content-Type":"application/json"},body:JSON.stringify({v:1,type:"ui."+op,data:{...data,_account:account}})});
  const value=await res.json(); if(!res.ok) throw Error(value.error || "Request failed"); return value;
}
function field(p, label, tag="input", value="") {
  const l=add(p,"label",label); const e=add(l,tag); e.value=value; return e;
}
function form(p,title,action) {
  const f=add(p,"form"); if(title)add(f,"h3",title);
  f.onsubmit=async e=>{e.preventDefault(); const b=f.querySelector("[type=submit]"); b.disabled=true;
    try{await action();}catch(err){notice(err.message);}finally{b.disabled=false;} };return f;
}
function submit(f,text){const b=add(f,"button",text,"primary");b.type="submit";}
function fold(p,text){const d=add(p,"details");add(d,"summary",text);return d;}
const md=window.markdownit({html:false,linkify:false});
md.renderer.rules.image=(tokens,i)=>md.utils.escapeHtml(tokens[i].content);
function math(source,display){return katex.renderToString(source,{displayMode:display,output:"mathml",trust:false,throwOnError:false,maxExpand:500});}
md.inline.ruler.before("escape","pudding_cups_math",(s,silent)=>{
  const pos=s.pos; if(s.src[pos]!=="$")return false;
  const delim=s.src.startsWith("$$",pos)?"$$":"$"; let end=pos+delim.length;
  while((end=s.src.indexOf(delim,end))>=0 && s.src[end-1]==="\\") end+=delim.length;
  if(end<0 || end===pos+delim.length)return false;
  if(!silent){const t=s.push("pudding_cups_math","",0);t.content=s.src.slice(pos+delim.length,end);t.block=delim==="$$";}
  s.pos=end+delim.length;return true;
});
md.renderer.rules.pudding_cups_math=(ts,i)=>math(ts[i].content,ts[i].block);
function markdown(p,text){const e=add(p,"div",undefined,"prose");e.innerHTML=md.render(text);}
function cards(p,items,empty){
  if(!items.length){add(p,"p",empty,"empty");return;}
  for(const b of items){const a=add(p,"article");const r=add(a,"div",undefined,"row");
    add(r,"strong",b.description||b.goal,"goal");add(r,"span",b.reward+" credits","badge");
    add(a,"p",b.owner+(b.kind==="task"?(b.publication?" · Published":" · Cup only"):" · "+b.fee+" referral credits"),"meta");
    if(b.cup && ws.groups.some(g=>g.id===b.cup))button(a,"Open cup",()=>{tab="caps";groupId=b.cup;moduleId=null;capabilitySection="tasks";draw();},"link");
    const d=fold(a,"Request details");add(d,"code",b.id);add(d,"p",b.env,"meta");
    if(b.kind==="task"){add(d,"pre",b.goal);members(add(d,"p","Reviewers: ","wrap"),b.required);}
    if(b.domain!=null)add(d,"pre",b.arg+" : "+b.domain);}
}
async function search(){
  add(view,"h1","Bounties & open tasks");const f=add(view,"form",undefined,"search");
  const q=add(f,"input");q.type="search";q.placeholder="Search by description, goal or cup";q.setAttribute("aria-label","Search open bounties");q.value=lastQuery;
  submit(f,"Search"); const meta=add(view,"p","","meta");const box=add(view,"div");
  async function run(){const v=++version;lastQuery=q.value;meta.textContent="Searching peers…";
    try{const r=await api("search",{text:q.value});if(v!==version)return;
      meta.textContent=r.items.length+" open · "+r.nodes+" responding nodes"+(r.partial?" · Partial mesh results":"");
      box.replaceChildren();cards(box,r.items,"No matching open tasks or bounties.");}catch(e){if(v===version)meta.textContent=e.message;}}
  f.onsubmit=e=>{e.preventDefault();run();};await run();
}
async function publicCups(container){
  const result=await api("cup-directory");
  if(!container.isConnected)return;
  for(const g of result.items.filter(g=>!ws.groups.some(local=>local.id===g.id))){
    const a=add(container,"article");
    button(a,g.name,()=>{
      version++;view.replaceChildren();button(view,"All cups",draw,"link");add(view,"h1",g.name);
      for(const n of g.notes)button(add(view,"article"),n.title,async()=>{
        const text=await api("published-note",n);
        view.replaceChildren();button(view,"All cups",draw,"link");add(view,"h1",n.title);markdown(view,text);
      },"link");
      for(const task of g.tasks)button(add(view,"article"),task,()=>{tab="search";lastQuery=task.slice(0,180);draw();},"link");
      for(const obj of g.objects){const card=add(view,"article");add(card,"strong",obj.title);add(card,"p",obj.hash,"meta wrap");}
      if(g.git)add(view,"pre","git clone cup://"+g.id);
    },"link");add(a,"p","Published by peers","meta");
  }
  if(result.partial)add(container,"p","Some peers could not be reached.","meta");
}
async function openGroupModule(g,m){
  const v=version;notice("Fetching group updates…");const missing=await api("refresh",{gid:g.id});if(version!==v)return;
  tab="caps";groupId=g.id;moduleId=m.id;await refresh();
  if(missing.length)notice("Showing the local replica. Some members could not be reached.");
}
function pendingReviews(workspace){
  return workspace.groups.flatMap(g=>g.events.filter(e=>e.kind!=="chat"&&!(e.kind==="proof"&&g.tasks.some(t=>t.id===e.parents[0]&&t.closed&&t.reward))&&!e.committed&&!e.signers.includes(workspace.identity.id)).map(e=>({g,e})));
}
const acceptLabels={task:"Accept task","publish-task":"Publish bounty",proof:"Accept proof",module:"Add module",
  markdown:"Accept revision",capability:"Accept revision",reference:"Add reference",binding:"Add object",
  "git-change":"Merge commit","git-public":"Publish commit",allocation:"Award points",seed:"Start seeding",unseed:"Stop seeding"};
function objectActions(p,g,e){
  if(!e||e.committed||e.kind==="chat"||e.signers.includes(ws.identity.id))return;
  if(e.kind==="proof"&&g.tasks.some(t=>t.closed&&t.reward&&t.id===e.parents[0]))return;
  if(e.publish||e.kind==="publish-task")add(p,"p","This makes the content available to peers.","meta");
  if(e.kind==="git-public")add(p,"p","This publishes the commit and its reachable Git history.","meta");
  const d=fold(p,"Review change");
  d.ontoggle=async()=>{if(d.open&&!d.querySelector("pre")){
    try{const r=await api("git-diff",{gid:g.id,event:e.id});add(d,"pre",r.diff);}catch(err){notice(err.message);}
  }};
  button(p,acceptLabels[e.kind]||"Accept change",async()=>{await api("approve",{gid:g.id,event:e.id});await refresh();},"primary");
}
function seedActions(p,g,e){
  if(!e?.committed)return;
  if(g.seeding.includes(e.id)){
    const path="cap-seeds/"+g.id+"/"+e.id+"/"+(e.kind==="seed"?"object":"note.md");
    add(p,"p",ws.objects[path]?"Serving from this cup":"Waiting for object bytes","meta");
    const stop=g.events.find(x=>x.kind==="unseed"&&x.parents[0]===e.id);
    if(stop)objectActions(p,g,stop);
    else button(p,"Request stop seeding",()=>append(g,{kind:"unseed",parents:[e.id]}));
  }else if(e.kind==="seed"){
    button(p,"Seed again",()=>append(g,{kind:"seed",parents:[g.id],title:e.title,source:e.source,object:e.object}));
  }else if(e.kind==="markdown"){
    const d=fold(p,"Share this revision");
    add(d,"p","Publish this text to peers when every member agrees.");
    button(d,"Publish and seed",()=>append(g,{kind:"markdown",module:e.module,text:e.text,parents:[e.id],publish:true}));
  }
}
function updateBadge(snapshot){
  const n=pendingReviews(snapshot).length;
  const button=document.querySelector('[data-tab="caps"]');
  button.textContent="Cups"+(n?" ("+n+")":"");
}

function cupForm(mode){
  version++;view.replaceChildren();button(view,"Back to cups",draw,"link");
  add(view,"h1",mode==="create"?"Create a cup":"Join a cup");
  if(mode==="create"){
    const f=form(view,"",async()=>{await api("create",{name:name.value,members:members.value.trim().split(/\s+/).filter(Boolean)});await stagedNotice();});
    const name=field(f,"Cup name");name.required=true;
    const members=field(f,"Invited member fingerprints (one per line)","textarea");submit(f,"Stage new cup");
  }else{
    const f=form(view,"",async()=>{await api("join",{invite:invite.value});await stagedNotice();});
    const invite=field(f,"Invitation");invite.required=true;submit(f,"Stage membership");
  }
}
async function stagedNotice(){await refresh();notice("Change staged for commit.");}
function groupList(){
  add(view,"h1","Cups");const actions=add(view,"div",undefined,"section-tabs");
  button(actions,"Create a cup",()=>cupForm("create"));button(actions,"Join a cup",()=>cupForm("join"));
  for(const g of [...ws.groups].sort((a,b)=>a.name.localeCompare(b.name))){
    const a=add(view,"article");button(a,g.name,async()=>{groupId=g.id;moduleId=null;capabilitySection="activity";await refresh();},"link");
    const count=pendingReviews(ws).filter(r=>r.g.id===g.id).length;
    add(a,"p",g.members.length+" members · "+g.events.filter(e=>e.format==="markdown"&&e.committed).length+
      " note sub-capabilities · "+g.seeding.length+" seed authorizations"+(count?" · "+count+" to approve":""),"meta");
  }
  const published=add(view,"div");publicCups(published).catch(e=>{if(published.isConnected)notice(e.message);});
}
async function append(g,event){await api("append",{gid:g.id,event}); await stagedNotice();}
function seedForm(g){
  if(!g.committed)return;
  const f=form(fold(view,"Propose an object to seed"),"",()=>append(g,{kind:"seed",title:title.value,
    source:source.value,object:hash.value,parents:[g.id]}));
  const pick=field(f,"Choose a local published object","select");add(pick,"option","Enter a peer object").value="";
  for(const [path,h] of Object.entries(ws.objects)){const o=add(pick,"option",path);o.value=path;}
  const title=field(f,"Object name"),hash=field(f,"SHA-256 digest"),source=field(f,"Source peer fingerprint","input",ws.identity.id);
  for(const el of [title,hash,source])el.required=true;
  pick.onchange=()=>{if(pick.value){title.value=pick.value;hash.value=ws.objects[pick.value];source.value=ws.identity.id;}};
  submit(f,"Share object");
}
let capabilitySection="modules";
function childForm(container,g,anchor){
  const f=form(fold(container,"Create sub-cup"),"",async()=>{
    await api("subcup",{gid:g.id,anchor,name:name.value,members:checks.filter(c=>c.checked).map(c=>c.value)});
    await stagedNotice();
  });
  const name=field(f,"Sub-cup name");name.required=true;
  const roster=add(f,"fieldset");add(roster,"legend","Child members");
  const checks=g.members.map(id=>{
    const l=add(roster,"label",undefined,"check"), c=add(l,"input");
    c.type="checkbox";c.checked=true;c.value=id;c.disabled=id===ws.identity.id;member(l,id);return c;
  });
  submit(f,"Stage sub-cup");
}
function childLink(container,g,e){
  const row=add(container,"article");add(row,"h3",e.title);
  members(add(row,"p","Child members: "),e.charter.body.members);
  if(!e.committed){waiting(row,g,e,"approve the sub-cup");objectActions(row,g,e);return;}
  const local=ws.groups.find(x=>x.id===e.child);
  if(local)button(row,"Open "+local.name,()=>openOwned(local));
  else if(e.charter.body.members.includes(ws.identity.id))
    button(row,"Stage membership",async()=>{await api("join",{invite:e.invite});tab="home";homeSection="Cups";await stagedNotice();});
}
function taskForm(g,parent){
  if(g.committed){
    const f=form(fold(view,parent===g.id?"Create task or bounty":"Create subtask"),"",()=>append(g,{kind:"task",parents:[parent],
      description:desc.value,goal:goal.value,reward:Number(reward.value),required:checks.filter(x=>x.checked).map(x=>x.value)}));
    const desc=field(f,"Description","textarea");desc.required=true;
    const goal=field(f,"Lean goal","input","Unit");goal.required=true;
    const reward=field(f,"Reward in credits (0 for a task)","input","0");reward.type="number";reward.min=0;
    const signers=add(f,"fieldset");add(signers,"legend","Proof reviewers");
    const checks=g.members.map(id=>{const l=add(signers,"label",undefined,"check");const c=add(l,"input");
      c.type="checkbox";c.value=id;c.checked=id===ws.identity.id;member(l,id);return c;});
    submit(f,"Propose task");
  }
}
function taskPage(g){
  add(view,"h2","Tasks & bounties");taskForm(g,g.id);
  for(const t of g.tasks){
    const a=add(view,"article");add(a,"h3",t.description);
    add(a,"p",(t.closed?"Completed":t.committed?"Open":"Awaiting task approval")+" · "+t.reward+" credits · "+
      (t.publication?"Published":t.publishing?"Publication pending":"Cup only"),"meta");
    add(a,"pre",t.goal);members(add(a,"p","Reviewers: ","wrap"),t.required);
    if(!t.committed){const e=g.events.find(e=>e.id===t.id);waiting(a,g,e,"accept this task");objectActions(a,g,e);}
    if(t.committed)childForm(a,g,t.id);
    for(const e of g.events.filter(e=>e.kind==="subcup"&&e.parents[0]===t.id))childLink(a,g,e);
    const publication=g.events.find(e=>e.kind==="publish-task"&&e.parents[0]===t.id);
    if(publication&&!t.publication){waiting(a,g,publication,"approve publication");objectActions(a,g,publication);}
    if(!t.closed&&t.committed){
      if(!t.publishing)button(a,"Propose mesh publication",()=>append(g,{kind:"publish-task",parents:[t.id]}));
      const refs=g.events.filter(e=>e.kind==="reference"&&e.parents[0]===t.id&&e.committed &&
        g.events.some(target=>target.id===e.parents[1]&&["proof","binding","task"].includes(target.kind)));
      const f=form(fold(a,"Submit a proof"),"",()=>append(g,{kind:"proof",parents:[t.id],term:term.value,uses:checks.filter(c=>c.checked).map(c=>c.value)}));
      const checks=refs.map(ref=>{const l=add(f,"label",ref.title,"check");const c=add(l,"input");c.type="checkbox";c.value=ref.id;return c;});
      const term=field(f,"Lean term","textarea");term.required=true;submit(f,"Submit proof");
    }
    const payout=g.points.entries.find(entry=>entry.kind==="bounty"&&entry.id===t.id);
    if(payout)showAmounts(a,payout.amounts,"Paid");
    for(const id of t.proofs){
      const e=g.events.find(x=>x.id===id);add(a,"pre",e.term);
      add(a,"p",t.required.filter(key=>e.signers.includes(key)).length+"/"+t.required.length+" reviews · "+status(g,e),"meta");
      if(!t.closed && !e.committed){
        const needed=t.required.filter(key=>!e.signers.includes(key));
        if(needed.length){const line=add(a,"p","Waiting for ");members(line,needed);line.append(" to accept the proof from ");member(line,e.author);}
        else waiting(a,g,e,"replicate this proof");
      }
      if(!t.closed && !e.committed && t.required.includes(ws.identity.id) && !e.signers.includes(ws.identity.id))
        button(a,"Accept proof",async()=>{await api("approve",{gid:g.id,event:id});await refresh();});
    }
  }
  const requests=ws.requests.filter(b=>b.cup===g.id||(!b.cup&&g.service==="proof-requests"));
  if(requests.length)cards(view,requests,"");
  if(!g.tasks.length&&!requests.length)add(view,"p","This cup has no tasks yet.","empty");
}
function showAmounts(container,amounts,verb="Award"){
  for(const [member,n] of Object.entries(amounts))
    members(add(container,"p",verb+" "+n+" points to ","wrap"),[member]);
}
function pointsPage(g){
  add(view,"h2","Cup points");
  add(view,"p",g.points.total+" total points");
  const table=add(view,"table",undefined,"balances");
  const head=add(add(table,"thead"),"tr");
  for(const title of ["Member","Points","Share"])add(head,"th",title);
  const body=add(table,"tbody");
  for(const [member,b] of Object.entries(g.points.members)){
    const row=add(body,"tr");const who=add(row,"td",undefined,"wrap");members(who,[member]);if(member===ws.identity.id)who.append(" (you)");
    add(row,"td",b.points);add(row,"td",b.percent.toFixed(2)+"%");
  }
  if(g.committed){
    const f=form(fold(view,"Allocate points"),"",()=>{
      const amounts={};
      for(const [id,input] of inputs)if(input.value && Number(input.value)>0)amounts[id]=Number(input.value);
      return append(g,{kind:"allocation",parents:[g.id],description:reason.value,amounts});
    });
    const reason=field(f,"Reason for the award");reason.required=true;reason.maxLength=1000;
    add(f,"p","Enter new points for each recipient. All members review this allocation.");
    const inputs=g.members.map(id=>{const input=field(f,"");member(input.parentElement,id);input.type="number";input.min=0;
      input.max=Number.MAX_SAFE_INTEGER;input.step=1;return [id,input];});
    submit(f,"Propose allocation");
  }
  add(view,"h3","Awards");
  if(!g.points.entries.length)add(view,"p","No points awarded yet.","empty");
  for(const e of g.points.entries){
    const a=add(view,"article");add(a,"strong",e.description);
    add(a,"p",e.kind==="bounty"?"Bounty payout":"Unanimous allocation","meta");showAmounts(a,e.amounts,"Awarded");
  }
  for(const e of g.events.filter(e=>e.kind==="allocation"&&!e.committed)){
    const a=add(view,"article");add(a,"strong",e.description);add(a,"p",status(g,e),"meta");showAmounts(a,e.amounts);
    if(!e.signers.includes(ws.identity.id))button(a,"Approve allocation",async()=>{await api("approve",{gid:g.id,event:e.id});await refresh();});
  }
}
function historyPage(g){
  const r=g.retention;
  add(view,"h2","Retained history");
  add(view,"p",r.active+" active events · "+r.discharged+" discharged · checkpoint "+r.generation);
  add(view,"p","Checkpoint "+r.checkpoint,"meta wrap");
  button(view,"Save a private copy",async()=>{
    const cache=await api("history-cache",{gid:g.id});
    const data=Uint8Array.from(atob(cache.data),c=>c.charCodeAt(0));
    const url=URL.createObjectURL(new Blob([data],{type:"application/json"}));
    const link=document.createElement("a");link.href=url;link.download="pudding-cups-history-"+cache.checksum+".json";
    link.click();setTimeout(()=>URL.revokeObjectURL(url),1000);
  });
  add(view,"p","Each member verifies the checkpoint. Active work and linked objects stay available. Delivered chat and completed work share a rolling window of 300 historical events.");
  button(view,g.cache_enabled?"Stop caching discharged content":"Keep a private cache of discharged content",async()=>{
    await api("history-settings",{gid:g.id,enabled:!g.cache_enabled});await refresh();
  });
  if(r.pending){
    const proposal=r.pending;add(view,"p","Proposed checkpoint · keep "+proposal.keep+" recent historical events · "+proposal.signers.length+"/"+g.members.length+" members");
    if(!proposal.signers.includes(ws.identity.id))button(view,"Approve checkpoint",async()=>{await api("approve",{gid:g.id,event:proposal.id});await refresh();});
  }
  if(!r.pending&&g.invite.startsWith(ws.identity.id+"/"))button(view,"Discharge eligible history now",async()=>{
    await api("compact",{gid:g.id});await refresh();notice("Checkpoint staged for commit.");
  });
}
let treeGroup=null, treePath=[];
function treePage(g){
  if(treeGroup!==g.id){treeGroup=g.id;treePath=[];}
  const events=new Map(g.events.map(e=>[e.id,e]));
  treePath=treePath.filter(x=>events.has(x.id));
  const here=treePath.at(-1)?.id||g.id, current=events.get(here);
  const title=e=>e.title||e.description||((e.kind==="proof"?e.term:e.kind)+" · "+short(e.id));
  const crumbs=add(view,"div",undefined,"section-tabs");
  button(crumbs,g.name,()=>{treePath=[];draw();});
  treePath.forEach((x,i)=>button(crumbs,x.label,()=>{treePath=treePath.slice(0,i+1);draw();}));
  if(current){
    add(view,"h2",title(current));add(view,"code",current.id);
    if(current.object)add(view,"p",(current.title||"Object")+" · "+current.object+" · source "+current.source,"wrap");
    if(current.kind==="allocation")showAmounts(view,current.amounts);
    if(current.kind==="reference")add(view,"p","Target "+current.parents[1],"wrap");
    if(current.kind==="git-change")commitObject(g,current);
    if(current.kind==="task"){add(view,"p",current.reward+" credits");members(add(view,"p","Reviewers: "),current.required);}
    if(current.kind==="subcup")childLink(view,g,current);
    else objectActions(view,g,current);
    seedActions(view,g,current);
    if(current.goal)add(view,"pre",current.goal);
    if(current.term)add(view,"pre",current.term);
    if(current.text)add(view,"pre",current.text);
  }
  for(const e of g.events){
    if(e.kind==="reference"&&e.committed){
      if(e.parents[0]!==here)continue;
      const target=events.get(e.parents[1]);if(!target)continue;
      button(view,e.title+" → "+title(target),()=>{treePath.push({id:target.id,label:e.title});draw();},"link");
    }else if(e.parents.includes(here) || (e.module===here && !e.parents.includes(here))){
      button(view,title(e),()=>{treePath.push({id:e.id,label:title(e)});draw();},"link");
    }
  }
  if(!g.committed||current&&!current.committed)return;
  if(!current)seedForm(g);
  if(!current||current.kind==="task"){taskForm(g,here);childForm(view,g,here);}
  const f=form(fold(view,"Add a type or typed term"),"",()=>append(g,{kind:"binding",parents:[here],title:name.value,
    goal:type.value,...(value.value?{term:value.value}:{})}));
  const name=field(f,"Object name"),type=field(f,"Lean type"),value=field(f,"Lean term (optional)");
  name.required=type.required=true;submit(f,"Propose object");
  const link=form(fold(view,"Add named reference"),"",()=>append(g,{kind:"reference",parents:[here,target.value],title:alias.value}));
  const alias=field(link,"Variable name");alias.required=true;
  const target=field(link,"Existing object","select");
  for(const e of g.events.filter(e=>e.committed&&e.kind!=="reference"&&e.id!==here))add(target,"option",title(e)+" · "+short(e.id)).value=e.id;
  submit(link,"Propose reference");
}
function commitObject(g,e){
  button(view,"View commit diff",async()=>{const r=await api("git-diff",{gid:g.id,event:e.id});add(view,"pre",r.diff);});
  const publication=g.events.find(x=>x.kind==="git-public"&&x.parents[0]===e.id);
  if(publication)objectActions(view,g,publication);
  else if(e.committed){
    const d=fold(view,"Publish this commit");
    add(d,"p","Anyone with the cup ID can fetch all files and ancestors reachable from this commit.");
    button(d,"Propose public access",()=>append(g,{kind:"git-public",commit:e.commit,parents:[e.id]}));
  }
}
function groupPage(g,home=false){
  if(!home){
  button(view,"All cups",()=>{groupId=null;moduleId=null;draw();},"link");add(view,"h1",g.name);
  const parent=g.origin&&ws.groups.find(x=>x.id===g.origin.cup);
  if(parent)button(view,"Back to "+parent.name,()=>openOwned(parent,parent.events.find(e=>e.id===g.origin.anchor)),"link");
  const bar=add(view,"div",undefined,"row");add(bar,"span",g.votes+" / "+g.members.length+" members joined","badge");
  button(bar,"Sync group",async()=>{const missing=await api("refresh",{gid:g.id});await refresh();notice(missing.length?missing.length+" members unreachable":"Group synchronized");});
  }
  if(!moduleId&&!home){
    const tabs=add(view,"div",undefined,"section-tabs");
    for(const [id,label] of [["activity","Activity"],["profile","Profile"],["tree","Object tree"],["children","Sub-cups"],["tasks","Tasks & bounties"],["points","Points"],["modules","Notes and modules"],["history","History"],["members","Members"]]){
      const b=button(tabs,label,()=>{capabilitySection=id;draw();});b.setAttribute("aria-pressed",String(capabilitySection===id));}
    if(capabilitySection==="activity"){
      if(g.profile?.description)add(view,"p",g.profile.description);
      for(const e of [...g.events].sort((a,b)=>b.tick-a.tick)){
        const card=add(view,"article");button(card,e.title||e.description||e.kind,()=>openOwned(g,e),"link");
        add(card,"p",status(g,e),"meta");objectActions(card,g,e);
      }
      if(!g.events.length)add(view,"p","No activity yet.","empty");return;
    }
    if(capabilitySection==="profile"){
      profileEditor(g);
      for(const e of g.events.filter(x=>x.kind==="profile"&&!x.committed)){
        const a=add(view,"article");add(a,"h3",e.title);add(a,"p",e.description);objectActions(a,g,e);
      }
      return;
    }
    if(capabilitySection==="children"){
      if(g.committed)childForm(view,g,g.id);
      for(const e of g.events.filter(x=>x.kind==="subcup"))childLink(view,g,e);
      return;
    }
    if(capabilitySection==="tree"){treePage(g);return;}
    if(capabilitySection==="history"){historyPage(g);return;}
    if(capabilitySection==="points"){pointsPage(g);return;}
    if(capabilitySection==="tasks"){taskPage(g);return;}
    if(capabilitySection==="members"){
      add(view,"h2","Members");for(const id of g.members){const p=add(view,"p",undefined,"meta wrap");member(p,id);add(p,"code",id);}
      const d=fold(view,"Invitation");add(d,"p",g.invite,"wrap");return;
    }
  }
  const mods=g.events.filter(x=>x.kind==="module");
  if(!moduleId){
    const handler=ws.handlers.find(h=>h.name===g.service);
    if(handler)add(view,"pre",handler.domain+" → "+handler.goal);
    add(view,"h2","Notes and shared modules");
    for(const m of mods){const a=add(view,"article");button(a,m.title,async()=>{const v=version;notice("Fetching group updates through the mesh…");const missing=await api("refresh",{gid:g.id});if(version!==v)return;moduleId=m.id;await refresh();if(missing.length)notice("Showing the local replica. Some members could not be reached.");},"link");
      add(a,"p",m.format+" · "+status(g,m),"meta");}
    if(g.committed){const f=form(fold(view,"Add a note or module"),"",()=>append(g,{kind:"module",format:fmt.value,title:title.value,
      ...(fmt.value==="package"?{reference:ref.value}:{}),
      ...(fmt.value==="markdown"&&cap.value?{capability:cap.value}:{}),
      parents:fmt.value==="markdown"&&cap.value?[g.id,cap.value]:[g.id]}));const title=field(f,"Module name");title.required=true;
      const fmt=field(f,"Format","select");for(const s of ["markdown","chat","package"])add(fmt,"option",s);
      const ref=field(f,"Package URL");const cap=field(f,"Associated group capability","select");add(cap,"option","Group only").value="";
      for(const x of mods.filter(x=>x.format==="capability"&&x.committed))add(cap,"option",x.title).value=x.id;
      cap.parentElement.hidden=!mods.some(x=>x.format==="capability");ref.parentElement.hidden=true;fmt.onchange=()=>{ref.parentElement.hidden=fmt.value!=="package";cap.parentElement.hidden=fmt.value!=="markdown";};
      submit(f,"Add module");}
    return;}
  const m=mods.find(x=>x.id===moduleId);if(!m)return;button(view,"All modules",()=>{moduleId=null;draw();},"link");add(view,"h2",m.title);
  if(!m.committed){add(view,"p",status(g,m),"badge");objectActions(view,g,m);return;}
  if(m.format==="package"){add(view,"pre",m.reference);return;}
  const items=g.events.filter(x=>x.module===m.id && x.kind===m.format);
  const byId=new Map(items.map(x=>[x.id,x]));const depths=new Map();
  function depth(x){if(!depths.has(x.id))depths.set(x.id,1+Math.max(0,...x.parents.filter(p=>byId.has(p)).map(p=>depth(byId.get(p)))));return depths.get(x.id);}
  items.sort((a,b)=>depth(a)-depth(b)||a.id.localeCompare(b.id));
  const heads=items.filter(x=>x.committed&&!items.some(y=>y.committed&&y.parents.includes(x.id)));
  const choices=[m,...items.filter(x=>x.committed)];
  const marks=new Map();const doc=m.format==="markdown"||m.format==="capability";
  const pending=doc&&items.some(x=>!x.committed)?fold(view,"Proposed changes awaiting members"):view;
  const history=doc&&items.some(x=>x.committed&&!heads.includes(x))?fold(view,"Earlier revisions"):view;
  for(const x of items){const a=add(!x.committed?pending:doc&&!heads.includes(x)?history:view,"article");
    add(a,"p",short(x.id)+" · "+status(g,x)+" · parents "+x.parents.map(short).join(", "),"meta");
    if(doc)markdown(a,x.text);else add(a,"p",x.text,"wrap");objectActions(a,g,x);seedActions(a,g,x);}
  let publish;
  const f=form(view,doc?"Write a revision":"Send a message",()=>append(g,{kind:m.format,module:m.id,text:body.value,...(publish?.checked?{publish:true}:{}),
    parents:[...marks].filter(([,e])=>e.checked).map(([id])=>id)}));
  const body=field(f,doc?"Markdown and LaTeX":"Message","textarea");body.required=true;body.maxLength=12000;
  if(doc&&heads.length===1)body.value=heads[0].text;
  if(m.format==="markdown"){
    const option=add(f,"label",undefined,"check");publish=add(option,"input");publish.type="checkbox";publish.checked=true;
    option.append("Publish and seed this revision after unanimous approval");
    const source=fold(f,"Use a project Markdown file");let loaded=false;
    source.ontoggle=async()=>{if(!source.open||loaded)return;
      try{const paths=await api("project-note-list");loaded=true;
        for(const path of paths)button(source,path,async()=>{body.value=await api("project-note",{path});body.dispatchEvent(new Event("input"));source.open=false;},"link");
        if(!paths.length)add(source,"p","No project Markdown files found.","meta");
      }catch(e){notice(e.message);}
    };
  }
  if(doc){const preview=fold(f,"Preview document");const area=add(preview,"div");
    preview.ontoggle=()=>{area.replaceChildren();if(preview.open)markdown(area,body.value);};
    body.oninput=()=>{if(preview.open){area.replaceChildren();markdown(area,body.value);}};}
  const parents=fold(f,"DAG parents");for(const x of choices){const l=add(parents,"label",undefined,"check");const c=add(l,"input");c.type="checkbox";
    c.checked=heads.length?heads.includes(x):x===m;marks.set(x.id,c);l.append(x===m?"Module root":short(x.id));}
  submit(f,doc?"Save revision":"Send message");
}
function status(g,x){return (x.committed?"Committed":"Pending")+" · "+x.votes+"/"+g.members.length+" members";}
function profileEditor(g){
  const current=g?g.profile:ws.profile;
  const f=form(view,g?"Cup profile":"Your public profile",async()=>{
    const fields={name:name.value.trim(),description:description.value};
    if(g)await api("append",{gid:g.id,event:{kind:"profile",title:fields.name,description:fields.description,parents:[g.id]}});
    else await api("publish-profile",{...fields,revision:current?.revision||0});
    await stagedNotice();
  });
  const name=field(f,"Display name","input",g?g.name:(current?.name||ws.identity.name));name.required=true;name.maxLength=80;
  const description=field(f,"Description","textarea",current?.description||"");description.maxLength=2000;
  if(!g||g.committed)submit(f,"Stage profile");
}
async function profilesPage(){
  const generation=version;
  add(view,"h2","Published profiles");const list=add(view,"div");add(list,"p","Searching peers…","meta");
  const result=await api("profiles");if(generation!==version)return;
  list.replaceChildren();
  for(const p of result.items){
    const a=add(list,"article");add(a,"strong",p.name);add(a,"p",p.id,"meta wrap");
    if(p.description)add(a,"p",p.description,"profile-description");
  }
  if(!result.items.length)add(list,"p","No published profiles found.","empty");
  if(result.partial)add(list,"p","Some peers or profiles could not be reached.","meta");
}
let homeSection="Activity";
function openOwned(g,e){
  tab="caps";groupId=g.id;moduleId=null;
  if(!e){capabilitySection="activity";}
  else{capabilitySection="tree";treeGroup=g.id;treePath=[{id:e.id,label:e.title||e.description||e.kind}];}
  draw();
}
function peerSettings(){
  add(view,"h2","Peer servers");
  const save=async(id,url)=>{await api("save-peer",{id:id.trim(),url:url.trim()});await refresh();};
  for(const [id,url] of Object.entries(ws.configuredPeers)){
    const a=add(view,"article");
    if(id===ws.defaultPeer.id)add(a,"h3","Pudding Cups bootstrap");
    add(a,"code",id);
    const f=form(a,"",()=>save(id,address.value));
    const address=field(f,"Server URL","input",url);address.type="url";address.required=true;
    submit(f,"Save URL");
    button(a,"Remove peer",async()=>{await api("remove-peer",{id});await refresh();});
  }
  if(!Object.keys(ws.configuredPeers).length)add(view,"p","No peer servers configured.");
  const f=form(view,"Add peer server",()=>save(key.value,url.value));
  const key=field(f,"Peer fingerprint");key.required=true;key.pattern="[0-9a-f]{64}";
  const url=field(f,"Peer URL");url.type="url";url.required=true;submit(f,"Add peer");
  const def=ws.defaultPeer;
  if(def.id!==ws.identity.id&&ws.configuredPeers[def.id]!==def.url)
    button(view,"Use default bootstrap",()=>save(def.id,def.url));
}
function homePage(){
  add(view,"h1","Home");
  const bar=add(view,"div",undefined,"section-tabs");
  for(const name of ["Activity","Objects","Requests","Files","Cups","Tasks & bounties","Notes and modules","Peer servers","Profile"]){
    const b=button(bar,name,()=>{homeSection=name;moduleId=null;draw();});b.setAttribute("aria-pressed",String(homeSection===name));
  }
  const personal=ws.groups.find(g=>g.id===ws.personal);
  if(homeSection==="Tasks & bounties"){taskPage(personal);return;}
  if(homeSection==="Notes and modules"){capabilitySection="modules";groupPage(personal,true);return;}
  if(homeSection==="Peer servers"){peerSettings();return;}
  if(homeSection==="Profile"){profileEditor();return;}
  let count=0;
  if(homeSection==="Cups"){
    for(const g of ws.groups){count++;button(add(view,"article"),g.name,()=>openOwned(g),"link");}
  }else if(homeSection==="Files"){
    for(const [path,hash] of Object.entries(ws.objects)){
      count++;const a=add(view,"article");add(a,"strong",path);add(a,"p",hash,"meta wrap");
      if(personal.committed){
        const f=form(fold(a,"Share from a cup"),"",()=>append(personal,
          {kind:"seed",parents:[personal.id],title:path,object:hash,source:ws.identity.id}));
        submit(f,"Seed file");
      }
      for(const g of [personal])for(const e of g.events.filter(e=>e.kind==="seed"&&e.object===hash)){
        add(a,"p",g.name+" · "+status(g,e),"meta");objectActions(a,g,e);seedActions(a,g,e);
      }
    }
  }else{
    const needs=new Set(pendingReviews(ws).map(({e})=>e.id));
    const rows=ws.groups.flatMap(g=>g.events.filter(e=>(e.author===ws.identity.id||
      homeSection==="Activity"&&(e.signers.includes(ws.identity.id)||needs.has(e.id)))&&(homeSection!=="Requests"||e.kind==="task")).map(e=>({g,e})));
    rows.sort((a,b)=>(b.e.tick||0)-(a.e.tick||0)||a.e.id.localeCompare(b.e.id));
    for(const {g,e} of rows){
      count++;const a=add(view,"article");button(a,e.title||e.description||e.kind,()=>openOwned(g,e),"link");
      add(a,"p",g.name+" · "+e.kind+" · "+(needs.has(e.id)?"Waiting for you":status(g,e)),"meta");
    }
    if(homeSection==="Requests"&&ws.requests.length){count+=ws.requests.length;cards(view,ws.requests,"");}
    if((homeSection==="Objects"||homeSection==="Activity")&&ws.profile){count++;button(add(view,"article"),ws.profile.name+" · Profile",()=>{tab="home";homeSection="Profile";draw();},"link");}
  }
  if(!count)add(view,"p","No "+homeSection.toLowerCase()+" for this account yet.","empty");
}
function draw(){
  updateCommitCount(ws);
  version++;view.replaceChildren();notice("");for(const b of document.querySelectorAll("nav button")){if(b.dataset.tab===tab)b.setAttribute("aria-current","page");else b.removeAttribute("aria-current");}
  if(tab==="home"){homePage();return;}
  if(tab==="profiles"){profilesPage().catch(e=>notice(e.message));return;}
  if(tab==="search"){search().catch(e=>notice(e.message));return;}
  const g=ws.groups.find(x=>x.id===groupId);if(g)groupPage(g);else groupList();
}
async function refresh(){ws=await api("workspace");const picker=$("#account");picker.replaceChildren();
  for(const a of ws.accounts)add(picker,"option",a.name+" · "+short(a.id)).value=a.id;picker.value=ws.identity.id;updateBadge(ws);$("#identity").textContent=ws.profile?.name||ws.identity.name;$("#fingerprint").textContent=ws.identity.id;draw();}
function currentCup(snapshot){
  return tab==="caps"&&groupId?snapshot.groups.find(g=>g.id===groupId)||snapshot.groups.find(g=>g.id===snapshot.personal):
    snapshot.groups.find(g=>g.id===snapshot.personal);
}
function updateCommitCount(snapshot){
  const g=currentCup(snapshot);
  const count=(snapshot.stageCounts[g.id]||0)+(g.id===snapshot.personal?(snapshot.stageCounts.home||0):0);
  $("#commit").textContent="Commit ("+count+")";
}
async function reviewDrafts(g=currentCup(ws),excluded=new Set()){
  const dialog=$("#staging"), rows=await api("staged",{gid:g.id});dialog.replaceChildren();
  add(dialog,"h2","Staged changes");add(dialog,"p",(ws.profile?.name||ws.identity.name)+" · "+(g.id===ws.personal?"Home":g.name),"meta");
  button(dialog,"Close",()=>dialog.close());
  if(g.committed){
    const f=form(dialog,"Stage a project file",async()=>{
      try{await api("stage-file",{gid:g.id,path:path.value});await refresh();await reviewDrafts(g,excluded);}
      catch(err){error.textContent=err.message;}
    });
    const path=field(f,"Project-relative path");path.required=true;submit(f,"Stage file");const error=add(f,"p","","meta");
  }
  const selected=()=>rows.filter(r=>!excluded.has(r.id)).map(r=>r.id);
  for(const row of rows){
    const a=add(dialog,"article"),e=row.args.event;
    const title=row.args.path||e?.title||e?.description||(e?.module&&g.events.find(m=>m.id===e.module)?.title)||e?.kind||row.op;
    const l=add(a,"label",undefined,"check"),c=add(l,"input");c.type="checkbox";c.checked=!excluded.has(row.id);l.append(title);
    c.onchange=()=>{if(c.checked)excluded.delete(row.id);else excluded.add(row.id);push.disabled=!selected().length;};
    add(a,"pre",row.diff);button(a,"Unstage",async()=>{await api("unstage",{id:row.id});await refresh();await reviewDrafts(g,excluded);});
  }
  const push=button(dialog,"Commit changes",async()=>{
    try{const result=await api("commit",{gid:g.id,ids:selected()});dialog.close();await refresh();
      notice(result.pending.length?"Committed locally. Some members still need to sync.":"Changes committed.");}
    catch(err){add(dialog,"p",err.message,"meta");}
  },"primary");push.disabled=!selected().length;
  if(!rows.length)add(dialog,"p","No staged changes.");
  if(!dialog.open)dialog.showModal();
}
$("#commit").onclick=()=>reviewDrafts().catch(e=>notice(e.message));
$("#account").onchange=e=>{sessionStorage.setItem("pudding-cups-account",e.target.value);location.reload();};
$("#refresh").onclick=()=>refresh().catch(e=>notice(e.message));
$("#nav").onclick=e=>{if(!e.target.dataset.tab||!ws)return;tab=e.target.dataset.tab;moduleId=null;if(tab==="caps"){groupId=null;moduleId=null;refresh().catch(e=>notice(e.message));}else draw();};
refresh().then(loadNames).catch(e=>{if(account && e.message==="unknown local account"){sessionStorage.removeItem("pudding-cups-account");location.reload();}else notice(e.message);});

// Refresh the inbox badge without interrupting a document draft.
setInterval(async()=>{
  if(!ws||document.hidden)return;
  try{
    const next=await api("workspace");updateBadge(next);updateCommitCount(next);
    const live=tab==="home"||(tab==="caps"&&groupId&&!moduleId);
    if(live&&!view.querySelector("details[open]")&&!view.contains(document.activeElement)&&
        JSON.stringify([ws.groups,ws.objects,ws.requests])!==JSON.stringify([next.groups,next.objects,next.requests])){
      ws=next;draw();
    }
  }catch{/* The next poll retries local connectivity. */}
},7000);
