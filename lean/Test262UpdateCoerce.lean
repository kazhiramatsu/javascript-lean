import Test262UpdateCoerceOrder

/-!
A successful script supplies a conversion derivation and the matching
source observations for every test, including repeated var initializers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateCoerce
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)

def Trial.Ordered (test : Trial) (h t : World) : Prop :=
  ∃ i out, test.shape.install h = some i ∧
    ObjectBox.read i.heap i.receiver (.symbol 11) = some .undef ∧
    i.Ordered test.op out ∧ test.observe out = some t

inductive Executed : World → List Trial → World → Prop where
  | done : Executed h [] h
  | next {test : Trial} : test.Ordered h u → Executed u tests t → Executed h (test::tests) t

def Passed (p : Program) (t : World) : Prop :=
  p.trials.isEmpty = false ∧ Executed p.start p.trials t

variable {h t u : World} {test : Trial} {trials : List Trial} {p : Program}

theorem one_iff : test.run h = some t ↔ test.Ordered h t := by
  rw [trial_iff]
  constructor
  · rintro ⟨i,out,setup,noHook,ran,seen⟩
    exact ⟨i,out,setup,noHook,(ordered_iff setup noHook).mp ran,seen⟩
  · rintro ⟨i,out,setup,noHook,ran,seen⟩
    exact ⟨i,out,setup,noHook,(ordered_iff setup noHook).mpr ran,seen⟩

theorem execute_iff : process h trials = some t ↔ Executed h trials t := by
  constructor
  · induction trials generalizing h with
    | nil => intro eq; cases eq; exact .done
    | cons trial rest ih =>
      rw [process]
      intro ok
      obtain ⟨s,first,next⟩ := unpack ok
      exact .next (one_iff.mp first) (ih next)
  · intro ok
    induction ok with
    | done => rfl
    | next first _ ih => rw [process]; exact repack (one_iff.mpr first) ih

theorem Executed.focus {pre post : List Trial}
    (ok : Executed h (pre ++ test::post) t) :
    ∃ before after, Executed h pre before ∧ test.Ordered before after ∧ Executed after post t := by
  induction pre generalizing h with
  | nil => cases ok with | next first next => exact ⟨_,_,.done,first,next⟩
  | cons x xs ih =>
    rw [List.cons_append] at ok
    cases ok with
    | next first next =>
      obtain ⟨_,_,before,step,rest⟩ := ih next
      exact ⟨_,_,.next first before,step,rest⟩

theorem Trial.Ordered.normal {a b : Update.Expected} {onError : Option Text}
    (ok : test.Ordered h t) (expected : test.check = .result a b onError) :
    ∃ i v u seen x want, test.shape.install h = some i ∧
      i.Ordered test.op (.normal v,u) ∧ t = captured u test.capture v ∧
      a.result = some seen ∧ ObjectBox.strict v seen = true ∧
      ObjectBox.lookup t "object" = some x ∧ b.result = some want ∧
      ObjectBox.strict x want = true := by
  obtain ⟨i,out,setup,_,ran,seen⟩ := ok
  obtain ⟨v,u,a',x,b',eq,rfl,old,expression,assigned,new,stored⟩ := observed expected seen
  rw [eq] at ran
  exact ⟨i,v,u,a',x,b',setup,ran,rfl,old,expression,(lookup_value _ _ _).trans assigned,new,stored⟩

theorem primitive_no_throw (v : V) (s : Text) :
    Compound.numeric v ≠ some (.throwValue (.primitive (.text s))) := by
  cases v with
  | primitive d =>
    cases d <;> try (intro bad; cases bad)
    all_goals
      unfold Compound.numeric
      intro bad
      obtain ⟨_,_,done⟩ := unpack bad
      cases done
  | _ => intro bad; cases bad

theorem Trial.Ordered.thrown {s : Text}
    (ok : test.Ordered h t) (expected : test.check = .message s) :
    ∃ i, test.shape.install h = some i ∧
      Conversion.Ordinary i.ops i.heap i.receiver .number (.throwValue (.primitive (.text s)),t) := by
  obtain ⟨i,out,setup,_,ran,seen⟩ := ok
  rw [message expected seen] at ran
  refine ⟨i,setup,?_⟩
  rcases abrupt ran (by intro x eq; cases eq) with done|⟨v,w,_,bad⟩
  · exact done
  · change (Compound.numeric v).map (fun out => (out,w)) = _ at bad
    cases hit : Compound.numeric v with
    | none => rw [hit] at bad; cases bad
    | some c =>
      rw [hit] at bad; cases bad
      exact False.elim (primitive_no_throw v s hit)

theorem Trial.Ordered.failed
    (ok : test.Ordered h t) (expected : test.check = .typeError) :
    ∃ i, test.shape.install h = some i ∧
      Objects.Update.toNumeric i.actions i.heap (.object i.receiver) = some (.typeError,t) := by
  obtain ⟨i,out,setup,noHook,ran,seen⟩ := ok
  rw [type_error expected seen] at ran
  refine ⟨i,setup,?_⟩
  have absent : i.ops.get i.heap i.receiver (.symbol 11) = some (.normal .undef,i.heap) :=
    repack noHook rfl
  have plain : Conversion.Exotic.run i.ops 11 i.heap (some .number) (.object i.receiver) =
      Conversion.ordinary i.ops i.heap i.receiver .number := by
    rw [Conversion.Exotic.run,Conversion.Exotic.fromObject,absent]; rfl
  change Objects.Compound.chain (Conversion.Exotic.run i.ops 11 i.heap
    (some .number) (.object i.receiver)) _ = _
  rw [plain]
  rcases abrupt ran (by intro x eq; cases eq) with done|⟨v,w,converted,bad⟩
  · rw [done.run]; rfl
  · rw [converted.run]; exact bad

theorem run_iff : p.run = some t ↔ Executed p.start p.trials t := execute_iff

theorem check_iff : p.check = true ↔ ∃ t, Passed p t := by
  rw [Program.check,Bool.and_eq_true]
  constructor
  · rintro ⟨nonempty,result⟩
    have ne : p.trials.isEmpty = false := by
      cases hit : p.trials.isEmpty with
      | false => rfl
      | true => rw [hit] at nonempty; cases nonempty
    cases hit : p.run with
    | none => rw [hit] at result; cases result
    | some => exact ⟨_,ne,run_iff.mp hit⟩
  · rintro ⟨last,ne,ran⟩
    rw [ne,run_iff.mpr ran]
    exact ⟨rfl,rfl⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p h, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p h

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check = true) (strict : Bool) : Pass strict (script strict src) := by
  obtain ⟨h,ok⟩ := check_iff.mp checked
  exact ⟨ts,p,h,lexedWith lexAll bind comment lex strict,read,ok⟩
end JsProof.Test262.UpdateCoerce
