import ObjectArrayFlatGap

/-!
An arbitrary proposal identifies the indices to visit. A schedule that
misses an inherited or newly inserted property cannot get through the
gap checker. Already-abrupt outcomes require no further visits.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayFlat.Gap
open Values

open ArraySearch.Gap (Plain)
variable {S : Type}

def path (base : ArraySearch.Ops S) (visit : Place S) (src n : Nat) (h : Heap S)
    (pos lo : Nat) : List Nat → Option (Output S)
  | [] => if skipped h src lo n n then some (.normal pos,h) else none
  | i::xs =>
    if skipped h src lo i n && decide (i < n) then
      Outcome.after (ArraySearch.probe base .indexOf h src i) fun slot t =>
        match slot with
        | none => path base visit src n t pos (i+1) xs
        | some x => Outcome.after (visit t pos i x) fun next u =>
            path base visit src n u next (i+1) xs
    else none

theorem through {A B : Type} {first : Option (Outcome S A)}
    {left right : A → Heap S → Option (Outcome S B)} {out : Outcome S B}
    (ok : Outcome.after first left = some out)
    (inner : ∀ x t, left x t = some out → right x t = some out) :
    Outcome.after first right = some out := by
  cases hit : first with
  | none => rw [hit] at ok;cases ok
  | some pair =>
    obtain ⟨result,h⟩ := pair
    rw [hit] at ok
    cases result with
    | normal x => exact inner x h ok
    | _ => exact ok

theorem path_sound {base : ArraySearch.Ops S} {visit : Place S}
    {src n pos lo : Nat} {h : Heap S} {plan : List Nat} {out : Output S}
    (ordinary : Plain base)
    (ok : path base visit src n h pos lo plan = some out) :
    walk base visit src h pos lo (n-lo) = some out := by
  induction plan generalizing h pos lo with
  | nil =>
    rw [path] at ok
    split at ok
    next empty =>
      rw [restore ordinary empty,Nat.sub_self,walk]
      exact ok
    next => cases ok
  | cons i xs ih =>
    rw [path] at ok
    split at ok
    next hit =>
      obtain ⟨empty,valid⟩ := Bool.and_eq_true_iff.mp hit
      rw [restore ordinary empty,succ_width (of_decide_eq_true valid),walk]
      apply through ok
      intro slot t tail
      cases slot with
      | none => exact ih tail
      | some _ => exact through tail (fun _ _ next => ih next)
    next => cases ok

def propose (src n : Nat) (h : Heap S) :=
  ArraySearch.Gap.positions ⟨n,0,false⟩ h src h.nodes.length

abbrev Plan (S : Type) := ObjectId → Nat → Heap S → List Nat

def finishWith (plan : Plan S) (o : Ops S) (width fuel src n : Nat)
    (mode : Mode) (target : ObjectId) (h : Heap S) : Option (Outcome S Value) :=
  if n ≤ width then
    let child := descend o target width fuel
    let visit := mapper o src (expand o target child mode.depth) mode.mapper
    let keys := plan src n h
    (path o.callback.base visit src n h 0 0 keys).map (Outcome.map fun _ => Value.object target)
  else none

def runWith (plan : Plan S) (o : Ops S) (width fuel : Nat) (h : Heap S) (r : Request) :=
  Outcome.after (ArraySearch.toObject o.callback.base h r.receiver) fun src t =>
    Outcome.after (measure o t src) fun n u =>
      Outcome.after (configure o u r.method) fun mode v =>
        Outcome.after (o.callback.allocate v src 0) (finishWith plan o width fuel src n mode)

def run (o : Ops S) := runWith propose o

variable {o : Ops S} {src target n width fuel : Nat} {h : Heap S}
  {r : Request} {mode : Mode} {out : Outcome S Value} {plan : Plan S}

theorem finish_sound (ordinary : Plain o.callback.base)
    (ok : finishWith plan o width fuel src n mode target h = some out) :
    finish o width fuel src n mode target h = some out := by
  rw [finishWith] at ok
  split at ok
  next bounded =>
    obtain ⟨_,hit,eq⟩ := Assign.map_some ok
    have full := path_sound ordinary hit
    rw [Nat.sub_zero] at full
    rw [finish,into,frame,ite_eq_left bounded,full]
    exact congrArg some eq
  next => cases ok

theorem sound (ordinary : Plain o.callback.base)
    (ok : runWith plan o width fuel h r = some out) :
    Executes o width fuel h r out :=
  invoke_iff.mp (through ok fun _ _ entered =>
    through entered fun _ _ measured =>
    through measured fun _ _ ready =>
    through ready fun _ _ attempted => finish_sound ordinary attempted)

theorem independent {other : Plan S} {second : Outcome S Value} {w f : Nat}
    (ordinary : Plain o.callback.base) (one : runWith plan o width fuel h r = some out)
    (two : runWith other o w f h r = some second) : out = second :=
  (sound ordinary one).deterministic (sound ordinary two)

end JsProof.Objects.ArrayFlat.Gap
