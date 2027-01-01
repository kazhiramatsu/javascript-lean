import FlowClassRangeMethods

/-! Both slots are probed before exchanging them. Moving a hole can
    delete the destination. Dense copying uses Get and always creates. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.RangeSchedule
open Objects
open Objects.ArrayRange (Action Request Ops Offset)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

open Objects.Assign (indexKey)

def writePair (m : Methods S Q R) (i lo hi : Nat) :
    Option Objects.Value → Option Objects.Value → Code S Q R Unit
  | none,none => .done (.normal ())
  | some a,some b => next (m.edit.put i (indexKey lo) b) fun _ => m.edit.put i (indexKey hi) a
  | none,some b => next (m.edit.put i (indexKey lo) b) fun _ => m.edit.erase i (indexKey hi)
  | some a,none => next (m.edit.erase i (indexKey lo)) fun _ => m.edit.put i (indexKey hi) a

theorem writePair_iff (ok : Models sys m ops) (i lo hi a b) :
    Implements sys (writePair m i lo hi a b)
      (fun h => ArrayRange.writePair ops.edit h i lo hi a b) := by
  cases a with
  | none => cases b with
    | none => exact Implements.done (Objects.Completion.normal ())
    | some y => exact chain (ok.edit.put i _ y) fun _ => ok.edit.erase i _
  | some x => cases b with
    | none => exact chain (ok.edit.erase i _) fun _ => ok.edit.put i _ x
    | some y => exact chain (ok.edit.put i _ y) fun _ => ok.edit.put i _ x

def exchange (m : Methods S Q R) (i lo hi : Nat) : Code S Q R Unit :=
  next (IndexSearch.probe m.edit.base .indexOf i lo) fun lower =>
  next (IndexSearch.probe m.edit.base .indexOf i hi) fun upper =>
    writePair m i lo hi lower upper

theorem exchange_iff (ok : Models sys m ops) (i lo hi) :
    Implements sys (exchange m i lo hi) (fun h => ArrayRange.exchange ops.edit h i lo hi) :=
  chain (IndexSearch.probe_iff ok.edit.base .indexOf i lo) fun a =>
  chain (IndexSearch.probe_iff ok.edit.base .indexOf i hi) fun b =>
    writePair_iff ok i lo hi a b

def action (m : Methods S Q R) : Action → Code S Q R Unit
  | .edit a => EditSchedule.action m.edit a
  | .exchange i lo hi => exchange m i lo hi
  | .dense i target k j => next (m.edit.base.get i (indexKey k)) (m.edit.create target j)
  | .create target k v => m.edit.create target k v

theorem action_iff (ok : Models sys m ops) (a) :
    Implements sys (action m a) (fun h => ArrayRange.Action.perform ops h a) := by
  cases a with
  | edit a => exact EditSchedule.action_iff ok.edit a
  | exchange i lo hi => exact exchange_iff ok i lo hi
  | dense i target k j =>
    exact chain (ok.edit.base.get i (indexKey k)) fun x => ok.edit.create target j x
  | create target k v => exact ok.edit.create target k v

theorem partial_exchange (ok : Models sys m ops) {h t u i lo hi y}
    (written : Runs sys (m.edit.put i (indexKey lo) y) h (.normal ()) t)
    (failed : Runs sys (m.edit.erase i (indexKey hi)) t .typeError u) :
    Runs sys (writePair m i lo hi none (some y)) h .typeError u :=
  (writePair_iff ok i lo hi none (some y)).mpr
    (ArrayRange.denied_delete ((ok.edit.put _ _ _).mp written) ((ok.edit.erase _ _).mp failed))

end JsProof.Flow.RangeSchedule
