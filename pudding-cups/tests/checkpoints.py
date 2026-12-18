"""Use signed events, the packaged cipher and bounded pages to exercise history rollovers."""
from pathlib import Path
import sys
import tempfile
from types import SimpleNamespace

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
import pudding_cups
import groups
import history
import replication


def test():
    sys.pudding_cups_executable=str(ROOT.parent/".lake/build/bin/pudding-cups")
    with tempfile.TemporaryDirectory() as tmp:
        pudding_cups.ROOT=Path(tmp)
        pudding_cups.STATE=pudding_cups.state_dir(pudding_cups.ROOT)
        pudding_cups.initialize(True)
        with pudding_cups.database(True) as db:
            a=pudding_cups.resolve_identity(db,"default")
            pudding_cups.create(db,"other")
            b=pudding_cups.resolve_identity(db,"other")
        gid=groups.create(a,"Private attendance",[b["id"]])
        def state(user):
            with pudding_cups.database() as db:return groups.read(db,user["id"],gid)
        servers={u["id"]:SimpleNamespace(box_keys=replication.box(0),sync_cups=True) for u in (a,b)}
        users={u["id"]:u for u in (a,b)}
        packets=[]
        def relay(server,user,kind,args,dest):
            endpoint=servers[dest]
            if kind=="replica-key":result={"box":endpoint.box_keys[:32].hex()}
            else:
                assert kind=="sealed-replica" and set(args)=={"box"}
                result=replication.receive(endpoint,users[dest],user["id"],args["box"])
                packets.append((args["box"],result))
            return {dest:result},False
        def sync(user,other,join=False):
            return replication.exchange(servers[user["id"]],user,gid,other["id"],relay,joining=join)
        sync(b,a,True)
        module=groups.append(a,gid,dict(kind="module",format="chat",title="Private attendance",parents=[gid]))
        sync(b,a)
        groups.approve(b,gid,module)
        sync(b,a)
        with pudding_cups.database(True) as db:
            db.execute("INSERT INTO history_settings VALUES(?,?)",(a["id"],gid))
        last=module
        # Independent delivered messages also support DAG branches (do not force a sequential writer lock).
        for i in range(307):
            last=groups.append(a,gid,dict(kind="chat",module=module,parents=[module],
                               text="Private attendance "+str(i)+" "+"x"*900))
        stale=state(a)
        assert len(list(replication.pages(stale)))>1
        for _ in range(3):
            sync(b,a);sync(a,b)
        sa,sb=state(a),state(b)
        assert sa==sb
        r=history.retention(sa)
        assert r["generation"]>0 and r["discharged"]==7 and len(sa["events"])==301,r
        with pudding_cups.database(True) as db:
            assert db.execute("SELECT count(*) FROM history_cache WHERE owner=?",(a["id"],)).fetchone()[0]==7
            assert db.execute("SELECT count(*) FROM history_cache WHERE owner=?",(b["id"],)).fetchone()[0]==0
            groups.merge(db,a,gid,stale)
        assert state(a)==sa
        assert "Private attendance" not in str(packets)
        try:replication.unseal(SimpleNamespace(box_keys=replication.box(0)),packets[-1][1])
        except ValueError:pass
        else:raise AssertionError("unrelated recipient decrypted the exchange")
        new=groups.append(a,gid,dict(kind="chat",module=module,parents=[last],text="Next event"))
        sync(b,a);sync(a,b);sync(b,a)
        assert new in state(b)["events"] and history.retention(state(a))["discharged"]==8
        with pudding_cups.database(True) as db:
            db.execute("DELETE FROM replicas WHERE owner=? AND gid=?",(b["id"],gid))
        sync(b,a,True)
        assert state(b)==state(a)
        # A manual early discharge needs another explicit signature, and its credits survive.
        task=groups.append(a,gid,dict(kind="task",goal="Unit",description="Receive",parents=[gid],
                           required=[a["id"]],reward=7))
        sync(b,a)
        groups.approve(b,gid,task)
        sync(b,a)
        proof=groups.append(a,gid,dict(kind="proof",term="Unit.unit",parents=[task]))
        sync(b,a);sync(a,b);sync(b,a)
        with pudding_cups.database(True) as db:
            groups.merge(db,a,gid,{"charter":sa["charter"],"events":{},"votes":{}},keep=0)
        sync(b,a)
        proposal=state(b)["candidate"]
        assert b["id"] not in proposal["votes"]
        groups.approve(b,gid,groups.hashed(proposal["proposal"]))
        sync(b,a);sync(a,b)
        final=state(b)
        assert task not in final["events"] and proof not in final["events"]
        assert groups.summary(gid,final)["points"]["total"]=="7"
    print("Passed 308 messages, multipage sealing, private cache, stale replay and checkpoint bootstrap.")


if __name__=="__main__":test()
