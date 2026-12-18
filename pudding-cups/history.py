"""Unanimous rolling checkpoints over a fixed roster. Active objects retain their IDs."""
from collections import defaultdict
import groups
from pudding_cups import require, identity_id

WINDOW = 300


def body(state):
    cp=state.get("checkpoint")
    return cp["proposal"]["body"] if cp else {}


def generation(state):
    return body(state).get("generation",0)


def author(event):
    return identity_id(event["body"]["key"])


def retention(state):
    cp=body(state)
    return {"generation":generation(state),"window":WINDOW,"active":len(state["events"]),
            "checkpoint":groups.hashed(state["checkpoint"]["proposal"]) if cp else groups.hashed(state["charter"]),
            "discharged":cp.get("discharged",0),
            "pending":({"id":groups.hashed(state["candidate"]["proposal"]),
                        "signers":sorted(state["candidate"]["votes"]),
                        "keep":state["candidate"]["proposal"]["body"]["keep"]}
                       if state.get("candidate") else None)}


def position(state,user):
    uid=user["id"]
    cut=body(state).get("cut",{}).get(uid,0)
    serial=max((e["body"].get("serial",0) for e in state["events"].values() if author(e)==uid),default=0)
    tick=max((e["body"].get("tick",0) for e in state["events"].values()),default=0)
    return dict(serial=max(cut,serial)+1,tick=max(body(state).get("tick",0),tick)+1)


def scope(state,cut):
    return {i:e for i,e in state["events"].items() if e["body"].get("serial",0)<=cut[author(e)]}


def projection(state,cut,keep,committed_ids=None):
    events=scope(state,cut)
    certified={i for i in events if groups.committed(state,i)} if committed_ids is None else set(committed_ids)
    require(certified<=events.keys() and all(groups.committed(state,i) for i in certified),"waiting for receipts")
    # A task family retires as a unit. Referenced objects and their dependencies remain active.
    families={}
    children=defaultdict(list)
    protected=set()
    for i,e in events.items():
        b=e["body"]
        if b["kind"] in ("proof","publish-task"):
            children[b["parents"][0]].append(i)
        if b["kind"]=="reference":
            protected.update(b["parents"])
        if b["kind"] in ("task","binding","subcup") and b["parents"][0] in events:
            protected.add(b["parents"][0])
        if i in certified and b["kind"] in ("chat","allocation"):
            families[i]=[i]
    # Keep live revision heads, active publications and the paired withdrawal until
    # its authorization can retire with it. Module roots remain active objects.
    revisions={i for i in certified if events[i]["body"]["kind"] in ("markdown","capability")}
    superseded_docs={p for i in revisions for p in events[i]["body"]["parents"] if p in revisions}
    withdrawn={events[i]["body"]["parents"][0]:i for i in certified if events[i]["body"]["kind"]=="unseed"}
    for i in superseded_docs:
        if events[i]["body"].get("publish") and i not in withdrawn:
            continue
        families[i]=[i,withdrawn[i]] if i in withdrawn else [i]
    for i,stop in withdrawn.items():
        if i in events and events[i]["body"]["kind"]=="seed":
            families[i]=[i,stop]
    git_changes={i for i in certified if events[i]["body"]["kind"]=="git-change"}
    superseded={events[i]["body"]["parents"][0] for i in git_changes}
    publications=sorted((events[i]["body"].get("tick",0),i) for i in certified
                        if events[i]["body"]["kind"]=="git-public")
    if publications:
        protected.add(events[publications[-1][1]]["body"]["parents"][0])
    for _,i in publications[:-1]:
        families[i]=[i]
        protected.add(events[i]["body"]["parents"][0])
    for i in git_changes & superseded:
        families[i]=[i]
    for t,ids in children.items():
        if any(i in certified and events[i]["body"]["kind"]=="proof" for i in ids):
            families[t]=[t,*ids]
    disposable={i for ids in families.values() for i in ids}
    # Pending events outside a completed family must keep their parents verifiable.
    for i,e in events.items():
        if i not in certified and i not in disposable:
            protected.update(e["body"]["parents"])
    def order(i):
        return (events[i]["body"].get("tick",0),i)
    recent=set(sorted(disposable,key=order,reverse=True)[:keep])
    retired=set()
    credit=dict(body(state).get("credit",{}))
    for family,ids in families.items():
        if protected.intersection(ids) or family in recent or all(i in recent for i in ids):
            continue
        b=events[family]["body"]
        if b["kind"]=="task" and b["reward"]:
            winner=min(i for i in ids if events[i]["body"]["kind"]=="proof" and i in certified)
            uid=author(events[winner])
            credit[uid]=credit.get(uid,0)+b["reward"]
        elif b["kind"]=="allocation":
            for uid,n in b["amounts"].items():
                credit[uid]=credit.get(uid,0)+n
        retired.update(ids)
    # Protected families are active work, so the rolling window applies to other history.
    return {"live":sorted(events.keys()-retired),"credit":credit,
            "discharged":body(state).get("discharged",0)+len(retired),
            "source":groups.hashed(sorted(events)),"tick":max([body(state).get("tick",0)]+[order(i)[0] for i in events])},certified


def candidate(state,gid,user,keep):
    if state.get("candidate") or user["id"]!=groups.signer("charter",state["charter"]):
        return
    if not groups.committed(state,gid) or len(state["events"])<=keep:
        return
    members=state["charter"]["body"]["members"]
    old=body(state).get("cut",{})
    seq={uid:set() for uid in members}
    for e in state["events"].values():
        n=e["body"].get("serial",0)
        if n>old.get(author(e),0): seq[author(e)].add(n)
    cut={uid:max([old.get(uid,0),*nums]) for uid,nums in seq.items()}
    if any(cut[uid]-old.get(uid,0)!=len(nums) for uid,nums in seq.items()):
        return  # A partially received page must finish before sealing its author's prefix.
    result,certified=projection(state,cut,keep)
    if result["discharged"]==body(state).get("discharged",0):
        return
    # During voting the exact receipt set is available on each replica. Retain only its hash in the final certificate.
    proposal=groups.sign(user,"checkpoint",group=gid,generation=generation(state)+1,
                         attempt=state.get("veto",{}).get("body",{}).get("attempt",0)+1,
                         previous=retention(state)["checkpoint"],cut=cut,keep=keep,
                         receipts=groups.hashed(sorted(certified)),**result)
    state["candidate"]={"proposal":proposal,"votes":{},"certified":sorted(certified)}


def ratify(state,gid,user,incoming=None,explicit=False):
    pending=incoming or state.get("candidate")
    if not pending: return
    proposal=pending["proposal"]
    b=proposal["body"]
    if b["generation"]<=generation(state): return
    roster=state["charter"]["body"]["members"]
    require(b["group"]==gid and b["generation"]==generation(state)+1 and
            b["previous"]==retention(state)["checkpoint"] and
            groups.signer("checkpoint",proposal)==groups.signer("charter",state["charter"]) and
            set(b["cut"])==set(roster) and type(b["keep"]) is int and 0<=b["keep"]<=WINDOW,
            "invalid checkpoint proposal")
    eid=groups.hashed(proposal)
    if b["attempt"]<=state.get("veto",{}).get("body",{}).get("attempt",0): return
    local=state.setdefault("candidate",{"proposal":proposal,"votes":{},"certified":pending["certified"]})
    require(local["proposal"]==proposal,"conflicting checkpoint proposal")
    require(groups.hashed(pending["certified"])==b["receipts"],"incorrect checkpoint receipts")
    for uid,v in pending["votes"].items():
        if uid not in local["votes"]:
            check_vote(uid,v,gid,eid,roster)
            local["votes"][uid]=v
    if user["id"] in local["votes"] or (b["keep"]<WINDOW and not explicit): return
    scoped=scope(state,b["cut"])
    if groups.hashed(sorted(scoped))!=b["source"] or not all(groups.committed(state,i) for i in pending["certified"]):
        return
    old=body(state).get("cut",{})
    for uid,n in b["cut"].items():
        floor=old.get(uid,0)
        require(type(n) is int and floor<=n<2**63,"invalid checkpoint boundary")
        seq=[e["body"].get("serial",0) for e in scoped.values() if author(e)==uid and e["body"].get("serial",0)>floor]
        require(len(seq)==len(set(seq))==n-floor,"incomplete author prefix")
    expected,_=projection(state,b["cut"],b["keep"],pending["certified"])
    require(all(b[k]==v for k,v in expected.items()),"checkpoint disagrees with signed history")
    removed=set(scoped)-set(b["live"])
    if any(i not in scoped and removed.intersection(e["body"]["parents"]+e["body"].get("uses",[]))
           for i,e in state["events"].items()):
        # An author has already extended a branch beyond the proposed cutoff. Its
        # signed veto prevents a unanimous certificate and allows a fresh round.
        veto=groups.sign(user,"checkpoint-veto",group=gid,generation=b["generation"],attempt=b["attempt"],event=eid)
        accept_veto(state,gid,veto)
        return
    local["votes"][user["id"]]=groups.sign(user,"checkpoint-vote",group=gid,event=eid)


def accept_veto(state,gid,veto):
    if not veto:return
    v=veto["body"]
    if v["generation"]!=generation(state)+1 or v["attempt"]<=state.get("veto",{}).get("body",{}).get("attempt",0):
        return
    require(v["group"]==gid and type(v["attempt"]) is int and v["attempt"]>0 and
            groups.signer("checkpoint-veto",veto) in state["charter"]["body"]["members"],"invalid checkpoint veto")
    state["veto"]=veto
    candidate=state.get("candidate")
    if candidate and candidate["proposal"]["body"]["attempt"]<=v["attempt"]:
        state.pop("candidate")


def can_extend(state,uid,parents):
    candidate=state.get("candidate")
    if candidate and uid in candidate["votes"]:
        b=candidate["proposal"]["body"]
        retired=set(scope(state,b["cut"]))-set(b["live"])
        require(not retired.intersection(parents),"checkpoint is retiring this dependency; sync and select a current object")


def check_vote(uid,v,gid,eid,roster):
    require(uid in roster and groups.signer("checkpoint-vote",v)==uid and
            v["body"]["group"]==gid and v["body"]["event"]==eid,"invalid checkpoint vote")


def install(state,gid,cp,db,user):
    if not cp: return
    proposal=cp["proposal"]
    b=proposal["body"]
    if b["generation"]<=generation(state):
        if b["generation"]==generation(state):
            require(proposal==state["checkpoint"]["proposal"],"conflicting certified checkpoint")
        return
    roster=state["charter"]["body"]["members"]
    require(groups.signer("checkpoint",proposal)==groups.signer("charter",state["charter"]) and
            b["group"]==gid and set(cp["votes"])==set(roster) and set(b["cut"])==set(roster),
            "missing unanimous checkpoint")
    for uid,v in cp["votes"].items():
        check_vote(uid,v,gid,groups.hashed(proposal),roster)
    live=set(b["live"])
    cache=db.execute("SELECT 1 FROM history_settings WHERE owner=? AND gid=?",(user["id"],gid)).fetchone()
    for i,e in list(scope(state,b["cut"]).items()):
        if i not in live:
            if cache:
                db.execute("INSERT OR IGNORE INTO history_cache VALUES(?,?,?,?,?)",
                           (user["id"],gid,i,b["generation"],groups.pack({"event":e,"votes":state["votes"][i]})))
            del state["events"][i],state["votes"][i]
    state["checkpoint"]={"proposal":proposal,"votes":cp["votes"]}
    state.pop("candidate",None)
    state.pop("veto",None)
