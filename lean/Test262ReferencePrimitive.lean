import Test262ReferencePrimitiveRead

/-!
A successful Script certifies all four receiver kinds, all original assertion values, the full program order and the effective assignment strictness. The stack of trap events stores the latest call first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferencePrimitive
open GeneratorMeta (V key ascii num str unpack repack)
open Objects (Object Descriptor ObjectId Outcome Key)
open Objects
open Values (Number Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AnnexProperty (allowed permit)
open Compound.ArithmeticNumber (sum)
open AsyncFromSync (take textToken numberToken start)
open FunctionNew.Read (Reader)

inductive Evaluates (remote strict writing : Bool) : Heap → List Step → Heap → Prop where
  | done : Evaluates remote strict writing h [] h
  | next : Action remote writing h x s →
      (∀ f n note, x = ⟨f,.write n note⟩ →
        ∃ u, install remote f h = some u ∧
          PrimitivePut.put (referenceStrict strict remote) (realm remote) hooks inert u
            (Family.base true remote f) targetKey rhs 3 = some (.normal (),s)) →
      Evaluates remote strict writing s xs t →
      Evaluates remote strict writing h (x::xs) t

theorem Trace.effective (path : Trace remote writing h xs t) (strict : Bool) :
    Evaluates remote strict writing h xs t := by
  induction path with
  | done => exact .done
  | next ran _ ih =>
    refine .next ran ?_ ih
    intro f n note eq
    cases eq
    cases ran with
    | put ok =>
      obtain ⟨u,_,_,_,setup,_,_,_,_,set,_⟩ := ok.effective strict
      exact ⟨u,setup,set⟩

theorem Evaluates.trace (path : Evaluates remote strict writing h xs t) :
    Trace remote writing h xs t := by
  induction path with
  | done => exact .done
  | next ran _ _ ih => exact .next ran ih

def Pass (remote strict : Bool) (src : String) :=
  ∃ ts p t, LexedWith lex strict src ts ∧
    Read.script ts = some (p,[]) ∧ p.steps.map Step.kind = families ∧
    p.remote = remote ∧
    Evaluates p.remote strict p.writing (initial p.writing) p.steps t

theorem pass_both {raw header body : String} {ts p remote}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ran : check remote p = true) (strict : Bool) :
    Pass remote strict (script strict raw) := by
  obtain ⟨read,order⟩ := parse_iff.mp parsed
  obtain ⟨same,t,path⟩ := check_iff.mp ran
  exact ⟨ts,p,t,lexedWith lex bind comment tokens strict,read,order,same,
    Trace.effective path strict⟩

theorem replay (ok : Pass remote strict src) :
    ∃ ts p, LexedWith lex strict src ts ∧ parse ts = some p ∧ check remote p = true := by
  obtain ⟨ts,p,t,seen,read,order,same,path⟩ := ok
  exact ⟨ts,p,seen,parse_iff.mpr ⟨read,order⟩,check_iff.mpr ⟨same,t,path.trace⟩⟩

theorem Pass.traps (ok : Pass remote strict src) :
    ∃ ts p t, LexedWith lex strict src ts ∧ parse ts = some p ∧ run p = some t ∧
      p.remote = remote ∧
      (p.writing = true → t.extra.events.length = 4 ∧
        trail t.extra.events = [.symbol,.boolean,.string,.number]) := by
  obtain ⟨ts,⟨r,w,xs⟩,t,seen,read,order,same,path⟩ := ok
  refine ⟨ts,⟨r,w,xs⟩,t,seen,parse_iff.mpr ⟨read,order⟩,
    run_iff.mpr path.trace,same,?_⟩
  change xs.map Step.kind = families at order
  change w = true → _
  intro yes
  subst w
  have count := path.trace.calls
  have sequence := path.trace.order
  have size := congrArg List.length order
  rw [List.length_map] at size
  change t.extra.events.length = xs.length + 0 at count
  change trail t.extra.events = (xs.map Step.kind).reverse ++ [] at sequence
  rw [size] at count
  rw [order] at sequence
  exact ⟨count,sequence⟩

end JsProof.Test262.ReferencePrimitive
