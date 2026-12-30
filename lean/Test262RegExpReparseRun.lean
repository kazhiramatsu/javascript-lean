import Test262RegExpReparseEntry

/-! The diagnostic concerns the literal's original source text,
never an implementation-dependent rendering of RegExp.prototype.source.
An unsupported parser result is not an error witness. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpReparse
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open RegExpMatch (resolve Resolved Lookup resolved)
open RegExpRecompile (Machine initial runtime allocate allocated Allocated method ports
  original codes ReadsFlags readsFlags)
open Objects.RegExpRecompile (Compiled compile compiled_iff Exit)
open RegExpInstantiate (dispatch Dispatched dispatched)
open RegExpModifier (Source createRx Entered entered)
open RegExpFlagArgument (ops mode)
open RegExpContext (Literal)
open RegExpRecompile (realm)
open StringScripts (World)

structure Program where
  target : Source
  construct : Bool
  flags : Text
  syntaxError : Bool
  deriving Lean.ToExpr

def Program.path (p : Program) := (if p.syntaxError then RegExpRecompile.Expect.syntaxError
  else RegExpRecompile.Expect.typeError).path ++ [RegExpModifier.ctorName]

def run (p : Program) : Option Machine := do
  if resolve initial.heap p.path then
    let (i,u) ← allocateLegacy initial p.target
    let (.syntaxError,t) ← dispatch (ops u) runtime (mode p.construct) u i
      (.primitive (.text p.flags)) | none
    return t
  else none

def check (p : Program) :=
  (run p).isSome && RegExpStrict.invalid p.target.x.pattern p.flags && p.syntaxError

structure Verified (p : Program) : Prop where
  expected : p.syntaxError = true
  forbidden : RegExpStrict.Rejected p.target.x.pattern p.flags
  resolved : Resolved initial.heap p.path
  evaluated : ∃ i u t, AllocatedLegacy initial p.target i u ∧
    Dispatched (ops u) runtime (mode p.construct) u i (.primitive (.text p.flags)) (.syntaxError,t)

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨valid,goal⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,reason⟩ := Bool.and_eq_true_iff.mp valid
  cases hit : run p with
  | none => rw [hit] at ok;cases ok
  | some t =>
    unfold run at hit
    split at hit
    next path =>
      obtain ⟨⟨i,u⟩,made,hit⟩ := Assign.bind_some_iff.mp hit
      obtain ⟨_,exit,hit⟩ := Assign.bind_some_iff.mp hit
      split at hit
      next =>
        exact ⟨goal,RegExpStrict.rejected reason,resolved path,i,u,_,allocatedLegacy made,
          dispatched exit⟩
      next => cases hit
    next => cases hit

end JsProof.Test262.RegExpReparse
