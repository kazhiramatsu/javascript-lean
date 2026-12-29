import Test262DateSecondMethod
import Test262DateFailureStop

/-!
The throwing object and the later counter have distinct closures.
The counter would increment if called. The normal prefix is converted
before throwing, and no conversion policy for other objects can run.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateFieldStop
open Objects Objects.Dates
open GeneratorMeta (V key)
open DateFieldRealm (Handle ops add)
open DateFailure (Available Caught exception raised)

abbrev State := World Nat
def harness : DateFailure.Harness := ⟨11,12⟩
def base : State :=
  let a := DateFieldRealm.initial (0 : Nat)
  let c := DateFieldRealm.fn.put (key "prototype") (.data (.object 12) true false false)
  let p := ({prototype := some 7} : Object).put (key "constructor") (.data (.object 11) true false true)
  (a.push c none).push p none

def initial := add (add base)

structure Ready (w : State) : Prop where
  global : DateFieldRealm.Ready w
  error : Available harness w
  bad : Handle w 13 14
  count : Handle w 15 16
  empty : w.heap.extra = 0

theorem prepared : DateFieldRealm.Ready base ∧ Available harness base := by
  have a := DateFieldRealm.ready (0 : Nat)
  let c := DateFieldRealm.fn.put (key "prototype") (.data (.object 12) true false false)
  let p := ({prototype := some 7} : Object).put (key "constructor") (.data (.object 11) true false true)
  exact ⟨(a.keep (World.pushed _ c none).2.2.2).keep (World.pushed _ p none).2.2.2,
    ⟨c,rfl,rfl⟩,⟨p,rfl,rfl⟩⟩

theorem ready : Ready initial := by
  obtain ⟨realm,error⟩ := prepared
  obtain ⟨a,obj⟩ := DateFieldRealm.added realm
  obtain ⟨b,count⟩ := DateFieldRealm.added (realm.keep a)
  exact ⟨(realm.keep a).keep b,(error.keep a).keep b,obj.keep b,count,rfl⟩

variable {w : State}

def fail : DateFieldRealm.Handler Nat :=
  fun h => (.throwValue (.object h.nodes.length),(h.allocate (DateFailure.error harness)).2)

def bump : DateFieldRealm.Handler Nat :=
  fun h => (.normal .undef,DateHook.increment h)

def Invoked (i f : ObjectId) (cb : DateFieldRealm.Handler Nat)
    (w : State) (r : Objects.Completion V) (t : State) :=
  Conversion.Exotic.Converts (ops i f cb) 0 w.heap (some .number) (.object i) (r,t.heap)

theorem aborts (pre : Ready w) :
    Invoked 13 14 fail w (.throwValue (exception w)) (raised harness w) :=
  DateFieldRealm.second pre.global pre.bad fail

theorem would_count (pre : Ready w) :
    Invoked 15 16 bump w (.normal .undef) (DateHook.bump w) ∧
      (DateHook.bump w).heap.extra = 1 :=
  ⟨DateFieldRealm.second pre.global pre.count bump,congrArg Nat.succ pre.empty⟩

def convert (later : Coerce Nat) : Coerce Nat
  | .object i,w =>
    if i = 13 then
      match Conversion.Exotic.run (ops 13 14 fail) 0 w.heap (some .number) (.object i) with
      | some (.throwValue ex,h) => some (.throwValue ex,{raised harness w with heap := h})
      | _ => none
    else later (.object i) w
  | v,w => numeric v w

theorem failed (pre : Ready w) (later : Coerce Nat) :
    convert later (.object 13) w = some (.throwValue (exception w),raised harness w) := by
  rw [convert,ite_eq_left rfl,Conversion.Exotic.run_iff.mpr (aborts pre)]

theorem prior (later : Coerce Nat) (w : State)
    {ns : List Epoch} (safe : ns.all Epoch.safe = true) :
    Converts (convert later) (ns.map Epoch.value) w (.normal ns) w := by
  induction ns with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at safe
    have hit : convert later x.value w = some (.normal x,w) := by
      have step := numeric_exact safe.1 w
      cases x <;> exact step
    exact .more hit (ih safe.2)

theorem caught (pre : Ready w) :
    Caught harness w (raised harness w) (exception w) ∧
    w.extendsHeap (raised harness w) ∧ Ready (raised harness w) := by
  obtain ⟨hit,ext⟩ := DateFailure.caught pre.error
  exact ⟨hit,ext,pre.global.keep ext,pre.error.keep ext,pre.bad.keep ext,pre.count.keep ext,pre.empty⟩

end JsProof.Test262.DateFieldStop
