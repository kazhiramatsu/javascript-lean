import Test262IntlDurationSplitRead
import Test262IntlDurationSplitHeap

/-!
An ordered traversal of 21 trials. Each step asserts zero remainder
then uses the maximum, its negation, the copy augmented by 1 ns, and
its negation in order. Fresh identities and prior nodes persist across
the nested loops. The conclusion is independent of rendering choices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationSplit
open Values Objects


open Intl.Duration
open IntlDurationPower (service)
open IntlDurationTime (periods maxSafe)
open Iteration.Proposal (integer)
variable {h t : Store} {q : Trial}

inductive Step (call : Calls Unit) (h : Store) (q : Trial) : Store → Prop where
  | next {a b c t : Store} :
      Loaded call h q a →
      q.final.remaining = 0 →
      Output a h.nodes.length q.final.parts false true →
      Flip call q.final.parts a h.nodes.length b →
      Output b a.nodes.length q.final.parts true true →
      Bump b h.nodes.length q.final.parts →
      c = extend b (q.final.parts.bump.bag false) →
      Output c b.nodes.length q.final.parts.bump false false →
      Flip call q.final.parts.bump c b.nodes.length t →
      Output t c.nodes.length q.final.parts.bump true false →
      Step call h q t

theorem advanceTrial (call : Calls Unit) (well : Well h) (cert : Score q) :
    ∃ t, Step call h q t ∧ Keeps h t := by
  obtain ⟨a,loaded⟩ := load call well cert
  have init := cert.later.live.1
  have first := well.kept loaded.held
  have normal := output first loaded.object init (cert.result false false)
  obtain ⟨b,flip⟩ := Intl.Duration.reverse call first.service.root init loaded.object
  have second := first.kept flip.kept
  have minimum := output second flip.result init (cert.result false true)
  have bigger := larger second.service.root (flip.kept.nodes loaded.object) cert.room
  have next := init.bump cert.room
  have keep := added b q.final.parts.bump
  have third := second.kept keep
  have bad := output third bigger.result next (cert.result true false)
  obtain ⟨t,flipBad⟩ := Intl.Duration.reverse call third.service.root next bigger.result
  have last := third.kept flipBad.kept
  have worse := output last flipBad.result next (cert.result true true)
  exact ⟨t,.next loaded cert.exhausted normal flip minimum bigger rfl bad flipBad worse,
    ((loaded.held.trans flip.kept).trans keep).trans flipBad.kept⟩

inductive Run (call : Calls Unit) : Store → List Trial → Store → Prop where
  | done {u : Store} : Run call u [] u
  | next {x y z q qs} : Step call x q y → Run call y qs z → Run call x (q::qs) z

theorem execute (call : Calls Unit) (well : Well h) {qs} (all : ∀ q ∈ qs, Score q) :
    ∃ t, Run call h qs t ∧ Keeps h t := by
  induction qs generalizing h with
  | nil => exact ⟨_,.done,⟨fun ok => ok⟩⟩
  | cons q qs ih =>
    obtain ⟨u,step,kept⟩ := advanceTrial call well (all _ (.head _))
    obtain ⟨t,later,ok⟩ := ih (well.kept kept) (fun _ m => all _ (.tail _ m))
    exact ⟨_,.next step later,kept.trans ok⟩

structure Passed (p : Program) : Prop where
  initialized : Intl.Created IntlUnboundMethods.ops (fun _ => IntlBrand.r.holder) .duration
    .omitted IntlBrand.r.ctor service.frame 11 service.created
  inputs : p.units = periods
  max : integer (.number (Number.ofNat maxSafe)) = some (Int.ofNat maxSafe) ∧
    (Int.ofNat maxSafe * 1000000000 + 999999999 : Int) = Int.ofNat limit
  count : (schedule p.units).length = 21
  exact : ∀ q ∈ schedule p.units, Score q
  table : Intl.ResultTable.Readable heap 12 list
  executed : ∀ call, ∃ t, Run call heap (schedule p.units) t ∧ Keeps heap t ∧ Well t

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  have actual : p.units = periods := of_decide_eq_true ok
  refine ⟨IntlUnboundMethods.installed service,actual,established,?_,?_,original.units,?_⟩
  · rw [actual];exact times
  · rw [actual];exact complete
  · rw [actual]
    intro call
    obtain ⟨t,done,kept⟩ := execute call original complete
    exact ⟨t,done,kept,original.kept kept⟩

end JsProof.Test262.IntlDurationSplit
