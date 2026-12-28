import Test262ReflectConstructCall

set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectConstruct
open Objects
open ReflectAbrupt (Store)

def install (h : Store) (x : String) : Option Store := do
  let i ← ReflectAbrupt.localObject h x
  guard (i != fn)
  ReflectAbrupt.define h x (Assignments.ascii "length") false

def step (h : Store) : Code → Option Store
  | .ordinary x => ReflectAbrupt.make h x .empty
  | .getter x => install h x
  | .check e xs => attempt h e xs
  | .functionDecl _ => none

def Step (h : Store) (stmt : Code) (t : Store) : Prop :=
  match stmt with
  | .check e xs => Abrupt h e xs t
  | _ => step h stmt = some t

theorem step_iff {h t : Store} {stmt : Code} : step h stmt = some t ↔ Step h stmt t := by
  cases stmt with
  | check => exact abrupt_iff
  | _ => exact Iff.rfl

def observation : Code → Bool
  | .check .. => true
  | _ => false

def run : Store → List Code → Option Store
  | h,[] => some h
  | h,c::cs => do run (← step h c) cs

inductive Steps : Store → List Code → Store → Prop where
  | nil : Steps h [] h
  | more : Step h c t → Steps t cs u → Steps h (c::cs) u

theorem run_iff {h t : Store} {p : List Code} :
    run h p = some t ↔ Steps h p t := by
  induction p generalizing h with
  | nil =>
    constructor
    · intro ok;cases ok;exact .nil
    · intro ok;cases ok;rfl
  | cons c cs ih =>
    constructor
    · intro ok
      obtain ⟨u,first,rest⟩ := Assign.bind_some_iff.mp ok
      exact .more (step_iff.mp first) (ih.mp rest)
    · intro ok
      cases ok with
      | more first rest => exact Assign.bind_some_iff.mpr ⟨_,step_iff.mpr first,ih.mpr rest⟩

end JsProof.Test262.ReflectConstruct
