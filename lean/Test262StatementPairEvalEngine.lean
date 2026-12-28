import Test262StatementPairEvalRead

/-!
ES2025 §19.2.1.1. The site is direct. The recognized inner text has no directive prologue. Empty results are converted only when leaving eval, after the last statement-list update.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StatementPairEval
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Object ObjectId Descriptor)
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open ArrowBindings (Store Closure)
open AnnexProperty (allowed permit)
open Objects.TopLevel (Env)
open StatementPair (Frame Place Ran)
open ArrowBindings (property)
open EvalResult (Site Engine perform)

def site (caller : Bool) : Site := ⟨caller,true⟩

def completion : Option V → EvalResult.Completion
  | none => .empty
  | some x => .normal x

theorem converted (slot : Option V) :
    EvalResult.transfer (completion slot) = .normal (StatementPair.observe slot) := by
  cases slot <;> rfl

def engine : Engine StatementPair.Program Frame where
  parse text := do pure (.body false (← recover text))
  eval direct strict p s := do
    guard direct
    let (v,t) ← StatementPair.run (.direct strict) p s
    pure (completion v,t)

theorem inherited (b) : (site b).strict false = b := by cases b <;> rfl

def call (strict : Bool) (text : Text) (s : Frame) : Option (V × Frame) := do
  let (.normal v,t) ← perform engine true (site strict) (.primitive (.text text)) s | none
  pure (v,t)

structure Called (strict : Bool) (text : Text) (s : Frame) (v : V) (t : Frame) : Prop where
  body : ∃ p slot, recover text = some p ∧
    Ran (.direct strict) p s slot t ∧ StatementPair.observe slot = v

theorem Called.perform_iff {strict text s v t}
    (ok : Called strict text s v t) (enabled : Bool) :
    perform engine enabled (site strict) (.primitive (.text text)) s = some (.normal v,t) ↔
      enabled = true := by
  obtain ⟨p,slot,code,execution,rfl⟩ := ok
  have decoded : engine.parse text = some (.body false p) := repack code rfl
  have ran : engine.eval (site strict).direct ((site strict).strict false) p s =
      some (completion slot,t) := by
    rw [inherited]
    exact repack (permit (show (site strict).direct = true from rfl))
      (repack (StatementPair.run_iff.mpr execution) rfl)
  cases enabled with
  | false =>
    rw [EvalResult.disabled _ _ _ (text := text) rfl]
    constructor <;> intro h <;> cases h
  | true =>
    have done := EvalResult.completed decoded ran
    rw [converted] at done
    exact ⟨fun _ => rfl,fun _ => done⟩

theorem call_iff {strict text s v t} :
    call strict text s = some (v,t) ↔ Called strict text s v t := by
  constructor
  · intro ok
    obtain ⟨⟨c,u⟩,performed,r⟩ := unpack ok
    cases c with
    | normal x =>
      cases r
      have law := EvalResult.perform_iff.mp performed
      generalize out : EvalResult.Completion.normal v = actual at law
      cases law with
      | identity impossible => cases impossible
      | invalid _ _ _ => cases out
      | empty same _ parsed =>
        cases same
        obtain ⟨_,_,h⟩ := unpack parsed
        cases h
      | complete same _ parsed ran =>
        cases same
        obtain ⟨p,code,h⟩ := unpack parsed
        cases h
        rw [inherited] at ran
        obtain ⟨_,_,rest⟩ := unpack ran
        obtain ⟨⟨slot,w⟩,re,h⟩ := unpack rest
        cases h
        rw [converted] at out
        cases out
        exact ⟨_,slot,code,StatementPair.run_iff.mp re,rfl⟩
    | _ => cases r
  · intro h
    exact repack ((h.perform_iff true).mpr rfl) rfl

theorem Called.exposes {strict text s v t} (ok : Called strict text s v t) :
    ∃ ts p slot, AnnexConflict.Recovered text ts ∧ StatementPair.parse ts = some p ∧
      Ran (.direct strict) p s slot t ∧ StatementPair.observe slot = v := by
  obtain ⟨p,slot,a,b,c⟩ := ok
  obtain ⟨ts,h,l⟩ := recovered a
  exact ⟨ts,p,slot,h,l,b,c⟩

end JsProof.Test262.StatementPairEval
