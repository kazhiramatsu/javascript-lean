import Test262TemporalBoundaryJourney

/-!
A block's const bindings begin uninitialized. Every initializer writes
once and subsequent reads see its value. Each new execution gets its
own cells even if an earlier iteration used the same names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TopLevel (Env)
open TemporalChain (Vars Write)

open TemporalDay (Pending Initialized bound unique)
abbrev Bindings := List (Key × V)

inductive Init (strict : Bool) : Env → Bindings → Env → Prop where
  | done : Init strict e [] e
  | more (h : Initialized (.script strict) e k v f)
      (rest : Init strict f xs g) : Init strict e ((k,v)::xs) g

structure Block (strict : Bool) (target : Object) (xs : Bindings) (g : Env) : Prop where
  trace : ∃ e, TemporalDay.Declare (.script strict) ⟨target,[]⟩ (xs.map Prod.fst) e ∧
    Init strict e xs g
  targetKept : g.target = target
  read : ∀ k v, (k,v) ∈ xs → g.read (.script strict) k = some v ∧
    ∀ x, g.assign (.script strict) k x = none

theorem initAll (strict : Bool) {xs : Bindings} {e : Env} (h : Pending e (xs.map Prod.fst)) :
    ∃ g, Init strict e xs g ∧ g.target = e.target ∧
      (∀ {q v}, TemporalDay.bound e q v → TemporalDay.bound g q v) ∧ ∀ k v, (k,v) ∈ xs → TemporalDay.bound g k v := by
  induction xs generalizing e with
  | nil => exact ⟨_,.done,rfl,fun b => b,fun _ _ h => nomatch h⟩
  | cons pair xs ih =>
    obtain ⟨k,v⟩ := pair
    obtain ⟨f,now,later⟩ := h.start (.script strict) v
    obtain ⟨g,done,kept,same,read⟩ := ih later
    refine ⟨g,.more now done,kept.trans now.target,fun b => same (now.keeps b),?_⟩
    intro name value mem
    cases mem with
    | head => exact same now.now
    | tail _ h => exact read _ _ h

theorem block (strict : Bool) (target : Object) {xs : Bindings}
    (ok : unique (xs.map Prod.fst)) : ∃ g, Block strict target xs g := by
  obtain ⟨e,decl,tdz,_,keep⟩ := TemporalDay.declare (.script strict) ok
    (e := ⟨target,[]⟩) (fun _ _ => rfl)
  obtain ⟨g,started,same,_,read⟩ := initAll strict tdz
  exact ⟨g,⟨e,decl,started⟩,same.trans keep,fun k v mem => (read k v mem).read _⟩

def constants (z x y a b : ObjectId) : Bindings :=
  [(key "end",.object z),(key "startYesterday",.object x),(key "endYesterday",.object y),
   (key "endReverse",.object a),(key "startReverse",.object b)]

theorem body (strict : Bool) (target : Object) (z x y a b : ObjectId) :
    ∃ g, Block strict target (constants z x y a b) g := by
  apply block
  change unique [key "end",key "startYesterday",key "endYesterday",key "endReverse",
    key "startReverse"] = true
  decide

end JsProof.Test262.TemporalBoundary
