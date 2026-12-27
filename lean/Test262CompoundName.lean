import Test262CompoundNameNamed

/-!
Success requires the actual update, followed by the ordinary read on
the *stored* binding. The closed-form criterion follows separately.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundName
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open FunctionMetadata (State ascii textValue)

def Passed (p : Program) (t : World) : Prop :=
  p.op.logical = true ∧
    (∃ v, Objects.Compound.Executes p.actions p.op p.start (.normal v,t)) ∧
    ∃ id, t.extra.read p.x = some (.object id) ∧
       ∃ u, Get calls t.extra.h id (key "name") (.object id) 1
         (.normal (textValue p.expected),u)

variable {p : Program} {t : World}

theorem run_iff : p.run = some t ↔ Passed p t := by
  unfold Program.run
  constructor
  · intro ok
    obtain ⟨_,logical,ok⟩ := unpack ok
    obtain ⟨⟨v,s⟩,executed,ok⟩ := unpack ok
    cases v <;> try cases ok
    obtain ⟨_,observed,done⟩ := unpack ok
    cases done
    unfold Program.observe at observed
    obtain ⟨obj,observed,done⟩ := unpack observed
    cases obj <;> try cases done
    obtain ⟨⟨out,_⟩,obtained,done⟩ := unpack done
    cases out <;> try cases done
    cases of_decide_eq_true (guarded done)
    exact ⟨guarded logical,⟨_,Objects.Compound.run_iff.mp executed⟩,_,
      observed,_,get_iff.mpr obtained⟩
  · rintro ⟨logical,⟨v,executed⟩,id,stored,u,obtained⟩
    rw [logical]
    exact repack rfl (repack (Objects.Compound.run_iff.mpr executed)
      (repack (show p.observe t = some () from by
        unfold Program.observe
        exact repack stored (repack (get_iff.mp obtained) (by
          change guard (decide (textValue p.expected = textValue p.expected)) = some ()
          rw [decide_eq_true rfl]
          rfl))) rfl))

theorem exactly : Passed p t ↔ p.op.logical = true ∧
    p.op.skip (.primitive p.initial) = false ∧ p.expected = ascii p.x ∧ t = p.final := by
  constructor
  · rintro ⟨logical,⟨v,executed⟩,id,stored,u,obtained⟩
    cases go : p.op.skip (.primitive p.initial) with
    | true =>
      have eq := executed.unique (Objects.Compound.run_iff.mp (short p go))
      cases eq
      have disagree : p.start.extra.read p.x = some (.primitive p.initial) := read_back _ _ _
      rw [disagree] at stored; cases stored
    | false =>
      have eq := executed.unique (continued p logical go)
      cases eq
      rw [assigned_value] at stored
      cases stored
      have equal := obtained.deterministic (observation p calls)
      have e := Completion.normal.inj (congrArg Prod.fst equal)
      exact ⟨logical,rfl,Datum.text.inj (Value.primitive.inj e),rfl⟩
  · rintro ⟨logical,go,expected,rfl⟩
    refine ⟨logical,⟨_,continued p logical go⟩,0,assigned_value p,p.final.extra.h,?_⟩
    rw [expected]
    exact observation p calls

theorem check_iff : p.check = true ↔ ∃ last, Passed p last := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok; cases ok
    | some => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨last,proof⟩
    rw [run_iff.mpr proof]; rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex strict,read,ok⟩
end JsProof.Test262.CompoundName
