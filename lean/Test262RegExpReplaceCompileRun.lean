import Test262RegExpReplaceCompileRow

/-! Top-level var instantiation happens once. Subsequent rows write
the new receiver and result into these same global bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpReplaceCompile
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpRecompile (Machine Parsed runtime)
open RegExpTemplate (text)
open StringMatchIterator (builtinExec)
open RegExpRecompile (method optional allocate allocated Allocated original scope)
open RegExpCallback (Action install)
open RegExpReplace (parameters functional Rendered Extracted Scanned unboxed)
open RegExpSubstitution (budget Applied applyCall applied_iff)
open RegExpLiveCursor (place Placed placed save Saved saved)
open RegExpProtocol (Kind)
open RegExpClosures (localVar write read_back)

structure Program where
  name : String
  result : String
  rows : List Row
  deriving Lean.ToExpr

def execute (n d : String) : List Row → World → Option World
  | [],h => some h
  | r :: rs,h => do execute n d rs (← step n d h r)

inductive Trace (n d : String) : List Row → World → World → Prop where
  | done : Trace n d [] h h
  | next : Step n d h r t → Trace n d rs t u → Trace n d (r :: rs) h u

theorem trace (ok : execute n d rs h = some t) : Trace n d rs h t := by
  induction rs generalizing h with
  | nil => cases ok; exact .done
  | cons r rs ih =>
    rw [execute] at ok
    obtain ⟨_,one,tail⟩ := Assign.bind_some_iff.mp ok
    exact .next (stepped one) (ih tail)

def run (p : Program) : Option World := do
  let a ← GlobalVar.introduce globalId initial (key p.name)
  let h ← GlobalVar.introduce globalId a (key p.result)
  execute p.name p.result p.rows h

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ a h t, (∀ strict, GlobalVar.Introduced globalId strict initial (key p.name) a ∧
      GlobalVar.Introduced globalId strict a (key p.result) h) ∧
    Trace p.name p.result p.rows h t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hr : run p with
  | none => rw [hr] at ok; cases ok
  | some t =>
    obtain ⟨a,name,tail⟩ := Assign.bind_some_iff.mp hr
    obtain ⟨h,result,rows⟩ := Assign.bind_some_iff.mp tail
    exact ⟨a,h,t,fun q => ⟨GlobalVar.introduced name q,GlobalVar.introduced result q⟩,
      trace rows⟩

end JsProof.Test262.RegExpReplaceCompile
