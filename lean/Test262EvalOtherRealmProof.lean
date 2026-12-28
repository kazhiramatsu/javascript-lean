import Test262EvalOtherRealmParse

/-!
Evaluate the selected body once. Unresolved typeof and the remote property assertion are both checked, as is the remote own data descriptor. The original callee's foreign frame supplies the entire write footprint.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalOtherRealm
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open Objects.Compound
open EvalCells (Store root top readValue read_iff_value context absent absent_iff)
open EvalVisibility (Body Recovered inner recovered)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken)
open FunctionNew.Read (Reader)

def run (p : Program) : Option Store := do
  guard (inner p.source = some (programBody p.name p.literal))
  guard (absent fresh top p.name)
  let (.empty,u) ← invoke p.name p.literal | none
  guard (absent entry top p.name)
  guard (p.callerType = ascii "undefined")
  guard (u.script.globals.own (key p.name) = some (.data (num p.literal) true true true))
  let v ← readValue u top root p.name
  guard (v = num p.property)
  pure u

structure Trace (p : Program) (t u : Store) (v : V) : Prop where
  source : inner p.source = some (programBody p.name p.literal)
  vacant : Env.Resolves (context p.name) fresh.heap top (.normal none,fresh.heap)
  instantiated : EvalVisibility.Evaluated .noLeak false false
    (programBody p.name p.literal) fresh t u v
  unresolved : Env.Resolves (context p.name) entry.heap top (.normal none,entry.heap)
  first : p.callerType = ascii "undefined"
  data : u.script.globals.own (key p.name) = some (.data (num p.literal) true true true)
  last : readValue u top root p.name = some (num p.property)

theorem run_iff {p u} : run p = some u ↔ ∃ t v, Trace p t u v := by
  constructor
  · intro ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨_,before,ok⟩ := unpack ok
    obtain ⟨⟨c,t⟩,called,ok⟩ := unpack ok
    cases c <;> try cases ok; done
    obtain ⟨_,unresolved,ok⟩ := unpack ok
    obtain ⟨_,ty,ok⟩ := unpack ok
    obtain ⟨_,desc,ok⟩ := unpack ok
    obtain ⟨z,lookup,ok⟩ := unpack ok
    obtain ⟨_,comp,ok⟩ := unpack ok
    cases ok
    obtain ⟨_,t,v,facts⟩ := EvalVisibility.evaluate_iff.mp called
    rw [allowed comp] at lookup
    exact ⟨t,v,allowed read,absent_iff.mp (allowed before),facts,
      absent_iff.mp (allowed unresolved),allowed ty,allowed desc,lookup⟩
  · rintro ⟨t,v,w⟩
    have c : invoke p.name p.literal = some (.empty,u) :=
      EvalVisibility.evaluate_iff.mpr ⟨rfl,t,v,w.instantiated⟩
    exact repack (permit w.source) (repack (permit (absent_iff.mpr w.vacant)) (repack c
      (repack (permit (absent_iff.mpr w.unresolved)) (repack (permit w.first)
        (repack (permit w.data) (repack w.last (repack (permit rfl) rfl)))))))

theorem Trace.effects {p t u v} (ok : Trace p t u v) (caller : Bool) :
    Called otherEvalRef p.source caller initial (.normal .undef) ⟨entry,u⟩ ∧
    v = num p.literal ∧ u.memory = fresh.memory := by
  have c : invoke p.name p.literal = some (.empty,u) :=
    EvalVisibility.evaluate_iff.mpr ⟨rfl,t,v,ok.instantiated⟩
  exact ⟨route ok.source c caller,ok.instantiated.numeric (n := p.literal) rfl,
    ok.instantiated.indirect_frame⟩

def Effects (caller : Bool) (p : Program) :=
  callerFrame = some entry ∧ ∃ t u v, Trace p t u v ∧
    Called otherEvalRef p.source caller initial (.normal .undef) ⟨entry,u⟩ ∧
    v = num p.literal ∧ u.memory = fresh.memory

def check (p : Program) := (run p).isSome

theorem check_iff (caller : Bool) (p : Program) : check p = true ↔ Effects caller p := by
  constructor
  · intro ok
    cases h : run p with
    | none => rw [check,h] at ok; cases ok
    | some u =>
      obtain ⟨t,v,w⟩ := run_iff.mp h
      exact ⟨launch,t,u,v,w,w.effects caller⟩
  · rintro ⟨_,t,u,v,w,_⟩
    rw [check,run_iff.mpr ⟨t,v,w⟩]
    rfl

end JsProof.Test262.EvalOtherRealm
