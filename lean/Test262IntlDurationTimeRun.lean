import Test262IntlDurationTimeTables
import Test262IntlDurationTimeRead

/-!
Both literal tables exist before the first enumeration. After each
outer Object.entries call, for-of reads exactly those pair arrays and
the corresponding source arrays. Subsequent fresh bag and result
allocations do not modify earlier arrays.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTime
open Values Objects


open Intl.Duration
open Intl.ResultTable (Readable Entries fields)
open GeneratorMeta (ascii)
open IntlDurationPower (service Case Runs sequence)
open IntlDurationReject (Stable)

structure Stage (g : Bool) (h t : Store) : Prop where
  lookup : ∀ k : Period, fill g (ascii k.axis.name) = .object (k.slot g)
  trial : ∃ u, Entries (address g) h u (fields (fill g) keys) ∧
    (∀ k : Period, Readable u (k.slot g) (numbersOf g k)) ∧ Runs u (batch g periods) t
  kept : ∀ {a o}, h.node a = some o → t.node a = some o
  stable : Stable service t

theorem advance (g : Bool) {h : Store} (live : Stable service h) (start : Data g h) :
    ∃ t, Stage g h t := by
  obtain ⟨u,outer⟩ := ordered.entries (fill:=fill g) start.table
  have here : Stable service u :=
    ⟨outer.keeps live.root,outer.keeps live.parent,outer.keeps live.receiver⟩
  obtain ⟨t,run,ok⟩ := sequence here (certified g periods)
  exact ⟨t,named g,⟨u,outer,(start.kept outer.keeps).contents,run⟩,
    fun v => run.preserves (outer.keeps v),ok⟩

structure Passed (p : Program) : Prop where
  checks : p.rejected = periods ∧ p.accepted = periods
  initialized : Intl.Created IntlUnboundMethods.ops (fun _ => IntlBrand.r.holder) .duration
    .omitted IntlBrand.r.ctor service.frame 11 service.created
  decrement : ∀ (p : Prefix) (little : Bool) (h : DataViews.Bytes),
    ∃ mid t, Previous.Run (.ofNat p.threshold) little h mid t
  expression : ∀ g k, ∀ f ∈ Period.forms k, Correct g k f
  inputs : ∀ g, Data g heap
  complete : ∃ u t, Stage false heap u ∧ Stage true u t ∧ ∀ g, Data g t
  count : 2 * ((batch false p.rejected).length + (batch true p.accepted).length) = 40

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  obtain ⟨u,a⟩ := advance false stored (loaded false)
  obtain ⟨t,b⟩ := advance true a.stable ((loaded true).kept a.kept)
  refine ⟨ok,IntlUnboundMethods.installed service,active,numbers,loaded,
    ⟨u,t,a,b,fun g => ((loaded g).kept a.kept).kept b.kept⟩,?_⟩
  rw [ok.1,ok.2]
  kernel_rfl

end JsProof.Test262.IntlDurationTime
