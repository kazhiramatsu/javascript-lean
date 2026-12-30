import Test262SmClassInstalledSpread
import ObjectArrayJoin

/-!
The joined object is the populated spread array. Its inherited join is looked up and the standard length and two indexed reads are performed in sequence. Conversions accept only the Number length and literal string elements of this profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassInstalled
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff deep deep_iff)

def ops : ArrayJoin.Ops Unit where
  base := {
    get := fun h i k => Objects.get deny h i k (.object i) h.nodes.length
    box := fun _ _ => none
    has := fun _ _ _ => none
    convert := fun h v => match v with
      | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
      | _ => none }
  text h v := match v with
    | .primitive (.text t) => some (.normal t,h)
    | _ => none

def join (h : Store) (a : Nat) (expected : Text) : Option Store := do
  let () ← verify h a "join" (.object joinId)
  let (.normal value,z) ← ArrayJoin.invoke ops h (.object a) .undef 2 | none
  guard (HarnessSelf.equal (.primitive (.text value)) (.primitive (.text expected)))
  pure z

def Joined (h : Store) (a : Nat) (expected : Text) (z : Store) :=
  Indexed.read h a (key "join") = some (.object joinId) ∧
    ∃ work, ArrayJoin.Executes ops h (.object a) .undef (.normal expected,z) work ∧ work ≤ 2

theorem join_iff {h a expected z} : join h a expected = some z ↔ Joined h a expected z := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,method,ok⟩ := unpack ok
    obtain ⟨⟨result,_⟩,run,ok⟩ := unpack ok
    cases result with
    | normal value =>
      obtain ⟨_,eq,done⟩ := unpack ok
      have same := (HarnessSelf.same_iff _ _).mp (guarded eq)
      cases Values.Datum.text.inj (Value.primitive.inj same)
      cases done
      exact ⟨verify_iff.mp method,ArrayJoin.invoke_iff.mp run⟩
    | _ => cases ok
  · rintro ⟨method,ran⟩
    exact repack (verify_iff.mpr method) (repack (ArrayJoin.invoke_iff.mpr ran)
      (repack (held ((HarnessSelf.same_iff _ _).mpr rfl)) rfl))

theorem Joined.sequence {h a expected z} (ok : Joined h a expected z) :
    ∃ p start xs, ArrayJoin.prepare ops h (.object a) .undef = some (.normal p,start) ∧
      ArrayJoin.Picks ops p.source start 0 xs z ∧ xs.length = p.length ∧
      expected = ArrayJoin.render p.separator 0 [] xs := by
  obtain ⟨_,_,run,_⟩ := ok
  obtain ⟨_,_,_,prep,choices,len,_,result⟩ := ArrayJoin.normal_result run
  exact ⟨_,_,_,prep,choices,len,result⟩

def finishGenerator (code : Code) (c : Nat) (expected : Text) (h : Store) : Option Store := do
  let (i,t) ← collect code c h
  join t i expected

def Generated (code : Code) (c : Nat) (expected : Text) (h z : Store) :=
  ∃ a t, Collected code c h a t ∧ Joined t a expected z

theorem finish_iff {code c expected h z} :
    finishGenerator code c expected h = some z ↔ Generated code c expected h z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,collect,showing⟩ := unpack ok
    exact ⟨_,_,collect_iff.mp collect,join_iff.mp showing⟩
  · rintro ⟨_,_,collect,showing⟩
    exact repack (collect_iff.mpr collect) (join_iff.mpr showing)

end JsProof.Test262.SmClassInstalled
