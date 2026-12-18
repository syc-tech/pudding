"""Keyboard-driven terminal workspace using the same node API as the web client."""
try:
    import curses
except ImportError:
    curses = None
import json
import textwrap


class Back(Exception):
    pass


def run(call):
    def workspace(screen):
        account=None
        def active(op,**args):
            if op in ("subcup","create","join","append","approve","compact","publish-profile"):
                return call("stage",_account=account,op_name=op,args=args)
            return call(op,_account=account,**args)
        ui = Terminal(screen,active) if screen is not None else Console(active)
        sections=["Activity","Objects","Requests","Files"]
        while True:
            try:
                ws = active("workspace")
                title = "Home   /   " + (ws["profile"] or ws["identity"])["name"]
                options=sections+["Cups","Bounties & open tasks","Personal tasks","Personal notes","Staged changes ("+str(ws["stageCounts"].get("home",0)+ws["stageCounts"].get(ws["personal"],0))+")","Profile","People","Peer servers","Switch account","Quit"]
                index=ui.menu(title,options)
                if index is None or options[index]=="Quit":return
                selected=options[index]
                if selected in sections:ui.home(ws,selected)
                elif selected=="Cups":ui.capabilities(ws)
                elif selected=="Bounties & open tasks":
                    ui.bounties(active("search",text=ui.input("Search by description, goal or cup"))["items"])
                elif selected.startswith("Staged changes"):
                    ui.staging(ws["personal"])
                elif selected in ("Personal tasks","Personal notes"):
                    group=next(g for g in ws["groups"] if g["id"]==ws["personal"])
                    ui.names={p["id"]:p["name"] for p in active("profiles")["items"]}
                    (ui.tasks if selected=="Personal tasks" else ui.modules)(group,ws)
                elif selected=="Peer servers":ui.peer_servers(ws)
                elif selected=="Profile":ui.profile_editor(ws)
                elif selected=="People":ui.profiles()
                else:
                    people=ws["accounts"]
                    account=people[ui.choose("Switch account",[p["name"]+" · "+p["id"][:12] for p in people])]["id"]
            except Back:
                continue
            except (ValueError, OSError) as error:
                ui.view("Request failed", str(error))

    if curses is None:
        workspace(None)
    else:
        try:
            curses.setupterm()
        except curses.error:
            workspace(None)
            return
        curses.wrapper(workspace)


class Terminal:
    def __init__(self, screen, call):
        self.screen = screen
        self.call = call
        screen.keypad(True)
        try:
            curses.curs_set(0)
        except curses.error:
            pass

    def line(self, row, text, attr=0):
        height, width = self.screen.getmaxyx()
        if 0 <= row < height:
            try:
                self.screen.addnstr(row, 0, text, max(0, width - 1), attr)
            except curses.error:
                pass

    def frame(self, title, hint):
        self.screen.erase()
        self.line(0, title, curses.A_BOLD)
        self.line(self.screen.getmaxyx()[0]-1, hint, curses.A_DIM)

    def menu(self, title, labels):
        pos = 0
        while True:
            self.frame(title, "↑ ↓  Select     Enter  Open     q / Esc  Back")
            height = max(1, self.screen.getmaxyx()[0] - 4)
            start = max(0, pos-height+1)
            if not labels:
                self.line(2, "No entries")
            for row, label in enumerate(labels[start:start+height], 2):
                select = start + row - 2 == pos
                self.line(row, (" › " if select else "   ") + str(label).replace("\n", " "), curses.A_REVERSE if select else 0)
            key = self.screen.getch()
            if key in (ord("q"), 27):
                return None
            if key in (curses.KEY_UP, ord("k")):
                pos = max(0,pos-1)
            if key in (curses.KEY_DOWN, ord("j")):
                pos = min(max(0,len(labels)-1),pos+1)
            if labels and key in (10,13,curses.KEY_ENTER):
                return pos

    def choose(self, title, labels):
        idx = self.menu(title, labels)
        if idx is None:
            raise Back()
        return idx

    def input(self, label):
        self.frame(label, "Enter  Submit     Empty input  Cancel")
        self.screen.move(2,0)
        curses.echo()
        try:
            data = self.screen.getstr(1023).decode()
        finally:
            curses.noecho()
        if not data:
            raise Back()
        return data

    def view(self, title, text):
        offset = 0
        while True:
            height, width = self.screen.getmaxyx()
            lines = [line for p in text.splitlines() for line in (textwrap.wrap(p,max(1,width-2)) or [""])]
            size = max(1,height-4)
            self.frame(title,"↑ ↓ / Page  Scroll     Enter / q  Back")
            for i,line in enumerate(lines[offset:offset+size],2):
                self.line(i,line)
            key=self.screen.getch()
            if key in (10,13,27,ord("q")):
                return
            if key in (curses.KEY_DOWN, ord("j"), curses.KEY_NPAGE):
                offset=min(max(0,len(lines)-size),offset+(size if key==curses.KEY_NPAGE else 1))
            if key in (curses.KEY_UP, ord("k"), curses.KEY_PPAGE):
                offset=max(0,offset-(size if key==curses.KEY_PPAGE else 1))

    def bounties(self, items):
        idx=self.choose("Bounties", [str(b["reward"])+" credits   "+b.get("description",b["goal"]) for b in items])
        self.view("Bounty", json.dumps(items[idx],indent=2,ensure_ascii=False))

    def staging(self,gid):
        excluded=set()
        while True:
            rows=self.call("staged",gid=gid)
            labels=[]
            for r in rows:
                event=r["args"].get("event")
                title=r["args"].get("path") or (event.get("title") or event["kind"] if isinstance(event,dict) else r["op"])
                labels.append(("[ ] " if r["id"] in excluded else "[x] ")+title)
            selected=[r["id"] for r in rows if r["id"] not in excluded]
            options=labels+["Stage project file"]+(["Commit selected changes"] if selected else [])
            index=self.choose("Staged changes",options)
            if index==len(rows):
                self.call("stage-file",gid=gid,path=self.input("Project-relative path"))
            elif index>len(rows):
                result=self.call("commit",gid=gid,ids=selected)
                self.view("Committed","Delivery pending" if result["pending"] else "Changes committed.")
                return
            else:
                row=rows[index]
                self.view(labels[index],row["diff"])
                choice=self.choose("Staged change",["Back","Toggle selection","Unstage"])
                if choice==1:excluded.symmetric_difference_update([row["id"]])
                if choice==2:self.call("unstage",id=row["id"])

    def capabilities(self, ws):
        groups=sorted(ws["groups"],key=lambda g:g["name"])
        remote=[g for g in self.call("cup-directory")["items"] if all(g["id"]!=local["id"] for local in groups)]
        idx=self.choose("Cups",["Create cup","Join cup"]+[g["name"] for g in groups]+[g["name"]+" · published" for g in remote])
        if idx>=len(groups)+2:
            g=remote[idx-len(groups)-2]
            options=[n["title"] for n in g["notes"]]+g["tasks"]+[o["title"] for o in g["objects"]]+(["Git repository"] if g["git"] else [])
            i=self.choose(g["name"],options)
            if i<len(g["notes"]):self.view(options[i],self.call("published-note",**g["notes"][i]))
            elif i<len(g["notes"])+len(g["tasks"]):self.bounties(self.call("search",text=options[i][:180])["items"])
            elif i<len(g["notes"])+len(g["tasks"])+len(g["objects"]):
                self.view(options[i],g["objects"][i-len(g["notes"])-len(g["tasks"])]["hash"])
            else:self.view(options[i],"git clone cup://"+g["id"])
            return
        if idx==0:
            name=self.input("Cup name")
            ids=self.input("Member fingerprints separated by spaces, or - for just you")
            self.call("create",name=name,members=[] if ids=="-" else ids.split())
            return
        elif idx==1:
            self.call("join",invite=self.input("Invitation"))
            return
        else:
            gid=groups[idx-2]["id"]
        self.open_cup(gid)

    def open_cup(self,gid):
        profiles=self.call("profiles")["items"]
        self.names={p["id"]:p["name"] for p in profiles}
        while True:
            ws=self.call("workspace")
            g=next(g for g in ws["groups"] if g["id"]==gid)
            options=["Notes and modules","Members and invitation","Sync","Tasks & bounties","Points","History","Object tree","Staged changes","Profile","Sub-cups"]
            index=self.menu(g["name"],options)
            if index is None:return
            choice=options[index]
            try:
                if choice=="Notes and modules":self.modules(g,ws)
                elif choice=="Profile":
                    self.profile_editor(ws,g)
                elif choice=="Members and invitation":self.view(choice,g["invite"]+"\n\n"+"\n".join(g["members"]))
                elif choice=="Sub-cups":self.subcups(g,ws)
                elif choice=="Object tree":self.object_tree(g,ws)
                elif choice=="Staged changes":self.staging(g["id"])
                elif choice=="History":self.history(g)
                elif choice=="Points":self.points(g)
                elif choice=="Tasks & bounties":self.tasks(g,ws)
                else:self.view("Sync complete","Unreachable members: "+str(self.call("refresh",gid=gid)))
            except Back:
                continue

    def peer_servers(self,ws):
        peers=ws["configuredPeers"]
        ids=list(peers)
        options=["Add peer"]+[peers[key]+" · "+key[:12] for key in ids]
        default=ws["defaultPeer"]
        if default["id"]!=ws["identity"]["id"] and peers.get(default["id"])!=default["url"]:
            options.append("Use default bootstrap")
        idx=self.choose("Peer servers · "+ws["identity"]["name"],options)
        if idx==0:
            self.call("save-peer",id=self.input("Peer fingerprint").strip(),url=self.input("Peer URL").strip())
        elif idx>len(ids):
            self.call("save-peer",**default)
        else:
            key=ids[idx-1]
            choice=self.choose(peers[key]+" · "+key,["Change URL","Remove peer"])
            if choice==0:self.call("save-peer",id=key,url=self.input("New peer URL").strip())
            else:self.call("remove-peer",id=key)

    def home(self,ws,section):
        if section=="Files":
            paths=list(ws["objects"])
            path=paths[self.choose("Files",paths)]
            self.view(path,ws["objects"][path])
            if self.choose(path,["Back","Share from a cup"])==1:
                g=next(g for g in ws["groups"] if g["id"]==ws["personal"])
                self.call("append",gid=g["id"],event=dict(kind="seed",parents=[g["id"]],title=path,
                          object=ws["objects"][path],source=ws["identity"]["id"]))
            return
        uid=ws["identity"]["id"]
        rows=[(g,e) for g in ws["groups"] for e in g["events"] if
              (e["author"]==uid or section=="Activity" and uid in e["signers"]) and
              (section!="Requests" or e["kind"]=="task")]
        rows.sort(key=lambda row:row[1].get("tick",0),reverse=True)
        labels=[g["name"]+" / "+(e.get("title") or e.get("description") or e["kind"]) for g,e in rows]
        legacy=ws["requests"] if section=="Requests" else []
        idx=self.choose(section,labels+[r["goal"] for r in legacy])
        if idx<len(rows):
            g,e=rows[idx]
            self.inspect_event(g,e,uid)
        else:self.view("Request",json.dumps(legacy[idx-len(rows)],indent=2))

    def inspect_event(self,g,e,uid):
        self.view(e.get("title") or e.get("description") or e["kind"],
                  json.dumps({k:v for k,v in e.items() if k not in ("key","signers","review")},indent=2,ensure_ascii=False))
        if not e["committed"] and e["kind"]!="chat" and uid not in e["signers"]:
            if self.choose("Review change",["Continue","View Git diff"])==1:
                self.view("Change",self.call("git-diff",gid=g["id"],event=e["id"])["diff"])
            if self.choose("Apply this change?",["Leave pending","Accept change"])==1:
                self.call("approve",gid=g["id"],event=e["id"])
        if e["kind"]=="git-change" and e["committed"]:
            publication=next((x for x in g["events"] if x["kind"]=="git-public" and x["parents"]==[e["id"]]),None)
            if publication:self.inspect_event(g,publication,uid)
            elif self.choose("Publish this commit and its full Git ancestry?",["Back","Propose public access"])==1:
                self.call("append",gid=g["id"],event=dict(kind="git-public",parents=[e["id"]],commit=e["commit"]))
        if e["id"] in g["seeding"] and self.choose("Object sharing",["Keep sharing","Request stop seeding"])==1:
            self.call("append",gid=g["id"],event=dict(kind="unseed",parents=[e["id"]]))

    def object_tree(self,g,ws):
        events={e["id"]:e for e in g["events"]}
        path=[(g["id"],g["name"])]
        while path:
            here=path[-1][0]
            entries=[]
            for i,e in events.items():
                if e["kind"]=="reference" and e["committed"] and e["parents"][0]==here:
                    entries.append((e["parents"][1],e["title"]+" → "+e["parents"][1][:12]))
                elif here in e["parents"] or here==e.get("module"):
                    entries.append((i,e.get("title") or e.get("description") or e["kind"]+" · "+i[:12]))
            actions=["View object","Add named reference","Add typed object"]
            if here==g["id"] or events[here]["kind"]=="task":actions.append("Create subtask")
            idx=self.menu(" / ".join(label for _,label in path),actions+[label for _,label in entries])
            if idx is None:
                path.pop()
            elif idx>=len(actions):
                path.append(entries[idx-len(actions)])
            elif idx==0:
                if here!=g["id"]:
                    self.inspect_event(g,events[here],ws["identity"]["id"])
                    return
                self.view("Cup",here)
            else:
                if idx==1:
                    choices=[e for e in events.values() if e["kind"]!="reference" and e["id"]!=here]
                    e=choices[self.choose("Reference target",[e.get("title") or e.get("description") or e["id"][:12] for e in choices])]
                    change=dict(kind="reference",parents=[here,e["id"]],title=self.input("Variable name"))
                elif idx==2:
                    change=dict(kind="binding",parents=[here],title=self.input("Name"),goal=self.input("Lean type"))
                    if self.choose("Value",["Type only","Provide term"]):change["term"]=self.input("Lean term")
                else:
                    change=dict(kind="task",parents=[here],description=self.input("Description"),
                                goal=self.input("Lean goal"),reward=int(self.input("Reward (0 for a task)")),
                                required=[ws["identity"]["id"]])
                self.call("append",gid=g["id"],event=change)
                return

    def history(self,g):
        r=g["retention"]
        self.view("Retained history",f"{r['active']} active, {r['discharged']} discharged.\nCheckpoint {r['generation']}: {r['checkpoint']}")
        options=["Stop private cache" if g["cache_enabled"] else "Keep private cache"]
        if r["pending"]:
            options.append("Approve checkpoint")
        elif g["invite"].startswith(self.call("workspace")["identity"]["id"]+"/"):
            options.append("Discharge eligible history now")
        if self.choose("Retention",options)==0:
            self.call("history-settings",gid=g["id"],enabled=not g["cache_enabled"])
        elif r["pending"]:
            self.call("approve",gid=g["id"],event=r["pending"]["id"])
        else:
            self.call("compact",gid=g["id"])

    def person(self,key):
        name=self.names.get(key)
        return f"{name} · {key[:12]}" if name else key[:12]

    def points(self,g):
        ledger=g["points"]
        lines=[f"{self.person(member)}   {b['points']} points   {b['percent']:.2f}%"
               for member,b in ledger["members"].items()]
        self.view("Cup points · "+ledger["total"]+" total","\n".join(lines))
        options=["Award history"]+(["Propose allocation"] if g["committed"] else [])
        if self.choose("Points",options)==0:
            self.view("Awards",json.dumps(ledger["entries"],indent=2,ensure_ascii=False))
            return
        reason=self.input("Reason for the award")
        amounts={}
        for member in g["members"]:
            n=int(self.input("New points for "+self.person(member)+" (0 to skip)"))
            if n:
                amounts[member]=n
        self.view("Review allocation",reason+"\n"+json.dumps(amounts,indent=2))
        if self.choose("Award these points?",["Cancel","Propose allocation"])==1:
            self.call("append",gid=g["id"],event=dict(kind="allocation",parents=[g["id"]],
                      amounts=amounts,description=reason))

    def profiles(self):
        result=self.call("profiles")
        profiles=result["items"]
        if not profiles:
            self.view("People","No published profiles found.")
            return
        i=self.choose("Published profiles",[p["name"]+" · "+p["id"][:12] for p in profiles])
        person=profiles[i]
        self.view(person["name"],person["id"]+"\n\n"+person["description"])

    def profile_editor(self,ws,g=None):
        profile=(g["profile"] if g else ws["profile"]) or {}
        name=g["name"] if g else profile.get("name",ws["identity"]["name"])
        self.view("Cup profile" if g else "Your public profile",name+"\n\n"+profile.get("description",""))
        if self.choose("Profile",["Edit profile","Back"])!=0:return
        name=self.input("Display name").strip()
        description=self.input("Description (- for empty)")
        description="" if description=="-" else description
        if g:
            self.call("append",gid=g["id"],event=dict(kind="profile",parents=[g["id"]],title=name,description=description))
        else:
            self.call("publish-profile",name=name,description=description,revision=profile.get("revision",0))

    def subcups(self,g,ws,anchor=None):
        links=[e for e in g["events"] if e["kind"]=="subcup" and (anchor is None or e["parents"]==[anchor])]
        actions=["Create sub-cup"] if g["committed"] else []
        if not actions and not links:return
        idx=self.choose("Sub-cups",actions+[e["title"] for e in links])
        if idx<len(actions):
            name=self.input("Sub-cup name")
            roster=g["members"]
            selected=self.input("Member numbers, or all: "+"  ".join(f"{i+1} {self.person(k)}" for i,k in enumerate(roster)))
            ids=roster
            if selected.strip()!="all":
                indices=[int(i) for i in selected.split()]
                if not all(1<=i<=len(roster) for i in indices):raise ValueError("Choose members from the parent roster")
                ids=[roster[i-1] for i in indices]
            self.call("subcup",gid=g["id"],anchor=anchor or g["id"],name=name,members=ids)
            return
        link=links[idx-len(actions)]
        if not link["committed"]:self.inspect_event(g,link,ws["identity"]["id"])
        elif any(child["id"]==link["child"] for child in ws["groups"]):self.open_cup(link["child"])
        elif ws["identity"]["id"] in link["charter"]["body"]["members"]:
            if self.choose(link["title"],["Back","Stage membership in Home"]):self.call("join",invite=link["invite"])
        else:self.view(link["title"],"Members: "+" ".join(link["charter"]["body"]["members"]))

    def tasks(self,g,ws):
        tasks=g["tasks"]
        requests=[b for b in ws["requests"] if b.get("cup")==g["id"] or
                  ("cup" not in b and g["service"]=="proof-requests")]
        options=["Create task or bounty"]+[("Completed · " if t["closed"] else "")+t["description"] for t in tasks]
        choice=self.choose("Tasks & bounties",options+[b["goal"] for b in requests])
        if choice >= len(options):
            self.view("Request",json.dumps(requests[choice-len(options)],indent=2))
            return
        if choice==0:
            description=self.input("Description")
            goal=self.input("Lean goal (Unit for a receipt task)")
            reward=int(self.input("Reward in credits (0 for a task)"))
            roster=g["members"]
            indices=self.input("Reviewers by number: "+"  ".join(f"{i+1} {self.person(k)}" for i,k in enumerate(roster)))
            selected=[int(i) for i in indices.split()]
            if not all(1<=i<=len(roster) for i in selected):
                raise ValueError("Choose members from the roster")
            event=dict(kind="task",parents=[g["id"]],description=description,goal=goal,
                       required=[roster[i-1] for i in selected],reward=reward)
        else:
            task=tasks[choice-1]
            self.view(task["description"],task["goal"]+"\n"+str(task["reward"])+" credits")
            if not task["committed"]:
                self.inspect_event(g,next(e for e in g["events"] if e["id"]==task["id"]),ws["identity"]["id"])
                return
            options=["Sub-cups"] if task["closed"] else ["Submit proof","Sub-cups"]
            if not task["closed"] and not task["publishing"]:
                options.append("Propose mesh publication")
            changes=[e for e in g["events"] if e["parents"]==[task["id"]] and e["kind"] in ("proof","publish-task")]
            idx=self.choose(task["description"],options+[e.get("term","Mesh publication")+" · "+e["id"][:12] for e in changes])
            if idx>=len(options):
                self.inspect_event(g,changes[idx-len(options)],ws["identity"]["id"])
                return
            action=options[idx]
            if action=="Sub-cups":
                self.subcups(g,ws,task["id"])
                return
            event=dict(parents=[task["id"]],kind="publish-task")
            if action=="Submit proof":
                refs=[e for e in g["events"] if e["kind"]=="reference" and e["committed"] and e["parents"][0]==task["id"]]
                uses=[e["id"] for e in refs if self.choose("Bind "+e["title"]+"?",["Skip","Use"])]
                event.update(kind="proof",term=self.input("Lean term"),uses=uses)
        self.call("append",gid=g["id"],event=event)

    def modules(self,g,ws):
        mods=[e for e in g["events"] if e["kind"]=="module"]
        idx=self.choose("Notes and modules",["Propose module"]+[m["title"] for m in mods])
        if idx==0:
            fmt=["markdown","chat","package"][self.choose("Module type",["Markdown","Chat","Package"])]
            event=dict(kind="module",format=fmt,title=self.input("Module name"),parents=[g["id"]])
            if fmt=="package":
                event["reference"]=self.input("Package URL")
        else:
            m=mods[idx-1]
            if not m["committed"]:
                self.inspect_event(g,m,ws["identity"]["id"]);return
            if m["format"]=="package":
                self.view(m["title"],m["reference"])
                return
            items=[e for e in g["events"] if e.get("module")==m["id"] and e["kind"]==m["format"]]
            choice=self.choose(m["title"],["Write "+("message" if m["format"]=="chat" else "revision")]+[e["text"][:80] for e in items])
            if choice:
                self.inspect_event(g,items[choice-1],ws["identity"]["id"])
                return
            items=[e for e in items if e["committed"]]
            parents={p for e in items for p in e["parents"]}
            event=dict(kind=m["format"],module=m["id"],text=self.input("Content"),
                       parents=[e["id"] for e in items if e["id"] not in parents] or [m["id"]])
            if m["format"]=="markdown" and self.choose("Publication",["Group members only","Publish and seed after approval"])==1:
                event["publish"]=True
        self.call("append",gid=g["id"],event=event)


class Console(Terminal):
    """Numbered terminal UI for platforms without curses."""
    def __init__(self, call):
        self.call = call

    def menu(self, title, labels):
        print("\n" + title)
        for n, label in enumerate(labels, 1):
            print(f"{n}. {label}")
        while True:
            choice = input("Selection (q to go back): ").strip()
            if choice in ("", "q"):
                return None
            if choice.isdigit() and 1 <= int(choice) <= len(labels):
                return int(choice)-1

    def input(self, label):
        text = input(label + ": ")
        if not text:
            raise Back()
        return text

    def view(self, title, text):
        print("\n" + title + "\n" + text)
        input("Press Enter to return.")
