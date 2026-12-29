import Test262TemporalLeapFinish

/-!
Each assignment introduces a block. The shared constructor binding survives
all subsequent blocks. Every result is checked before the next assignment.
Instantiate the general theorem in a concrete heap as well.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLeap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Leap
open TemporalInvalid (Site Realm Live Fixture Attempt Operand Ready Op)
open TemporalText (Expect Bound)
open GeneratorMeta (key V ascii)

open TemporalInfinity (Along Sequence sequenceAt)
variable {S : Type} {r : Realm} {s : Site} {b : Option Fixture}
  {w u t z : World S} {i j : ObjectId} {src : Source} {arg : V} {x : Step} {strict : Bool}

def Execute (strict : Bool) (r : Realm) (s : Site) (b : Option Fixture)
    (i : ObjectId) (block : Block) (w t : World S) :=
  ∃ arg u, Assigned r w block.src arg u ∧
    Sequence (Call strict r s b i block.src arg) block.steps u t

theorem execute (strict : Bool) (live : Live r s w) (clean : TemporalTypes.Clean r w)
    (ctx : Bound r w s b i) {block : Block} (ok : safe s b block = true) :
    ∃ t, Execute strict r s b i block w t ∧ w.extendsHeap t := by
  obtain ⟨a,u,fresh,held,wu⟩ := assign r w block.src
  have all := (Bool.and_eq_true_iff.mp ok).2
  have every : Along (Call strict r s b i block.src a) block.steps u := by
    intro step mem z uz
    have wz := World.append wu uz
    exact call strict (live.preserved wz) (clean.preserved wz) (ctx.preserved wz)
      (held.more uz) (every all _ mem)
  obtain ⟨_,steps,ut⟩ := sequenceAt every 0
  exact ⟨_,⟨_,_,fresh,steps⟩,World.append wu ut⟩

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  ∃ i u, TemporalInvalid.Setup r w p.binding i u ∧
    Sequence (Execute strict r p.site p.binding i) p.blocks u t

structure Verified (helpers strict : Bool) (p : Program) : Prop where
  supported : permitted p.site = true
  nonempty : (!p.blocks.isEmpty) = true
  harness : p.blocks.any (fun u => u.steps.any usesHelper) = helpers
  runs : ∀ {S : Type} {r : Realm} {w : World S}, Live r p.site w → TemporalTypes.Clean r w →
    ∃ t, Executed strict r p w t ∧ w.extendsHeap t

variable {p : Program} {helpers : Bool}

theorem verified (ok : check helpers p = true) (strict : Bool) : Verified helpers strict p := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨supported,init⟩,nonempty⟩,harness⟩,all⟩ := ok
  refine ⟨supported,nonempty,harness,?_⟩
  intro S r w live clean
  obtain ⟨i,u,setup,ctx,wu⟩ := TemporalText.bound r w init
  have every : Along (Execute strict r p.site p.binding i) p.blocks u := by
    intro block mem z uz
    have wz := World.append wu uz
    exact execute strict (live.preserved wz) (clean.preserved wz) (ctx.preserved uz) (every all _ mem)
  obtain ⟨_,blocks,ut⟩ := sequenceAt every 0
  exact ⟨_,⟨_,_,setup,blocks⟩,World.append wu ut⟩

theorem realized (valid : Verified helpers strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ TemporalTypes.Clean r w ∧
      Executed strict r p w t ∧ w.extendsHeap t := by
  have live := TemporalInvalid.Example.live p.site
  have clean : TemporalTypes.Clean TemporalInvalid.Example.realm
      (TemporalInvalid.Example.world p.site) := ⟨{},rfl,rfl,fun _ => rfl⟩
  obtain ⟨_,run,ext⟩ := valid.runs live clean
  exact ⟨_,_,_,live,clean,run,ext⟩

end JsProof.Test262.TemporalLeap
