import Test262ModuleGlobalRun
import Test262ModuleGlobalRead
import Test262DynamicAwaitLiteral
import Test262DynamicArgumentLoad

/-!
A one-argument arrow captures a module environment location at creation. The argument arrives later from another module. Applying the closure writes the captured slot, returns the assignment value, and leaves every other binding untouched. The projected ModuleGlobal callback agrees when specialized to that argument.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicUpdate
open Values
open ModuleLive
open Objects.Assign (bind_some_iff)

structure Closure where
  target : Location
  parameter : String
  deriving Repr

structure Installed where
  name : String
  fn : Closure
  deriving Repr

def install (host : ModuleGlobal.Host) (owner prop target parameter : String) :
    Option Installed := do
  let .globalObject ← ModuleGlobal.acquire host .functionCall | none
  guard (ModuleGlobal.fresh prop && decide (target ≠ parameter))
  return ⟨prop,⟨⟨owner,target⟩,parameter⟩⟩

def Installed.find (p : Installed) (x : String) : Option Closure :=
  if x = p.name then some p.fn else none

def write (f : Closure) (env : Env) (arg : Datum) :=
  setValue env f.target (.scalar arg)

def invoke (p : Installed) (key : String) (env : Env) (arg : Datum) : Answer := do
  let f ← p.find key
  write f env arg

theorem captured {host owner prop target parameter p}
    (ok : install host owner prop target parameter = some p) :
    ModuleGlobal.acquire host .functionCall = some .globalObject ∧ ModuleGlobal.fresh prop = true ∧
      target ≠ parameter ∧ p = ⟨prop,⟨⟨owner,target⟩,parameter⟩⟩ := by
  unfold install at ok
  obtain ⟨v,acquired,h⟩ := bind_some_iff.mp ok
  cases v with
  | callable | scalar | space => cases h
  | globalObject =>
    obtain ⟨_,accepted,h⟩ := bind_some_iff.mp h
    cases h
    have valid := DynamicArgument.guard_ok accepted
    rw [Bool.and_eq_true] at valid
    exact ⟨acquired,valid.1,of_decide_eq_true valid.2,rfl⟩

theorem callback (p : Installed) (env : Env) (arg : Datum) :
    invoke p p.name env arg = write p.fn env arg := by
  rw [invoke,Installed.find,ite_eq_left rfl]
  rfl

theorem misses {p : Installed} {key} (different : key ≠ p.name) (env : Env) (arg : Datum) :
    invoke p key env arg = none := by
  rw [invoke,Installed.find,ite_eq_right different];rfl

def replace (p : Installed) (env : Env) (d : Datum) :=
  put env p.fn.target (.direct true (some (.scalar d)))

structure Updated (p : Installed) (env : Env) (arg : Datum) (t : Env) : Prop where
  call : invoke p p.name env arg = some (.value (.scalar arg),t)
  exactStore : t = replace p env arg
  value : get t p.fn.target = some (.value (.scalar arg))
  unchanged : ∀ loc, loc ≠ p.fn.target → slot loc t = slot loc env
  applied : ModuleGlobal.invoke ⟨env,[(p.name,.update p.fn.target arg)],0⟩ p.name =
    some ⟨t,[(p.name,.update p.fn.target arg)],0⟩

theorem changed {p env old} (initialized : slot (Installed.fn p).target env =
    some (.direct true (some old))) (arg : Datum) : Updated p env arg (replace p env arg) := by
  have wrote : setValue env p.fn.target (.scalar arg) =
      some (.value (.scalar arg),replace p env arg) := by
    rw [setValue,initialized];rfl
  have field : slot p.fn.target (replace p env arg) = some (.direct true (some (.scalar arg))) :=
    here _ _ _
  refine ⟨(callback p env arg).trans wrote,rfl,?_,fun _ ne => elsewhere _ ne _,?_⟩
  · rw [ModuleLive.get,field,Option.bind_eq_bind,Option.bind_some]
    dsimp only
    rw [localRead,field];rfl
  · unfold ModuleGlobal.invoke
    dsimp only
    rw [ModuleGlobal.find,ite_eq_left rfl]
    dsimp only
    rw [wrote]
    rfl

theorem write_const {p env old} (initialized : slot (Installed.fn p).target env =
    some (.direct false (some old))) (arg : Datum) :
    invoke p p.name env arg = some (.raised .typeError,env) := by
  rw [callback,write,setValue,initialized];rfl

theorem write_tdz {p env mutable} (empty : slot (Installed.fn p).target env =
    some (.direct mutable none)) (arg : Datum) :
    invoke p p.name env arg = some (.raised .reference,env) := by
  rw [callback,write,setValue,empty];rfl

end JsProof.Test262.DynamicUpdate
