import Test262RegExpWordReload
import Test262RegExpWordTrace

/-! The projection at helper return retains the actual exec property
and the symbol counter. Match arrays, iterator results and generator
objects are local and never published by this grammar. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpWord
open Objects
open Strings.WordPattern (Cursor)
open StringScripts (World State getter)

theorem ObjectReply.extra (ok : ObjectReply h t value flag) : t.extra = h.extra := by
  obtain ⟨_,created,_⟩ := ok
  exact created.2.2.2

theorem Delivered.extra (ok : Delivered g h item t) : t.extra = h.extra := by
  cases ok with
  | endOfInput done => exact done.extra
  | matched made _ _ _ returned _ =>
    exact returned.extra.trans (congrArg (fun p : ObjectId × World => p.2.extra) made.symm)

theorem Updated.extra (live : Live v c h) (ok : Updated v c h value d t) :
    t.extra = h.extra := by
  cases ok with
  | skip => rfl
  | write set _ =>
    have same := Option.some.inj ((set_iff.mp set).symm.trans (set_iff.mp (live.update d).1))
    exact congrArg (fun r : Outcome State Bool => r.2.extra) same

theorem Applied.extra (live : Live v c h) (ok : Applied v g s c h r t) :
    t.extra = h.extra := by
  obtain ⟨u,w,out⟩ := ok.effects
  exact out.extra.trans (w.extra live)

theorem Compared.extra (live : Live v c h) (ok : Compared v g s c h tests t) :
    t.extra = h.extra := by
  induction ok with
  | stop done _ _ => exact done.extra live
  | yieldOne next _ _ _ ih => exact (ih next.preserved).trans (next.extra live)

def Projects (b : Binding) (h : World) :=
  Get getter h StringFlags.prototype exec (.object StringFlags.prototype) 1
    (.normal b.handler,h) ∧ h.extra.issued = b.issued

theorem projected {b : Binding} (start : Reloaded b s g)
    (run : Compared b.handler g s (.ready 0) (b.start g).2 tests h)
    (kept : Live b.handler .completed h) : Projects b h :=
  ⟨⟨_,.own kept.handler (d := .data b.handler true false true) rfl,.data⟩,
    congrArg StringScripts.State.issued (run.extra start.ready)⟩

theorem reentry (b : Binding) : Projects b b.realm.heap := ⟨get_iff.mpr rfl,rfl⟩

end JsProof.Test262.RegExpWord
