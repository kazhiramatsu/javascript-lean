import FlowClassRegExpStatementFrame

/-! A relational witness may include an enlarged function heap. Recover an
    executable witness using the actual target and constructor instead of
    assuming that every relationally admissible heap was allocated exactly. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpStatement.StatementFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch isolate)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V allocate fire fires)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringFlags (Realm)
open RegExpModifier (initial createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff)
open RegExpContext.ContextFlow (heapCell Plan)
open Flow.Linear (Cell)
open ReturnFlowComposition (follow follow_eq)

theorem second {h p i r} (ok : Evaluated h p i r) :
    ∃ u created, Prepared h p.first u ∧
      createRx ⟨state u p.first,{}⟩ p.literal = some created := by
  obtain ⟨u,_,made,_,first,_⟩ := ok
  rw [program,BlockAbrupt.follow,leading] at first
  dsimp only [Option.bind_eq_bind,Option.bind_some] at first
  obtain ⟨_,evaluated,_⟩ := Assign.bind_some_iff.mp first
  obtain ⟨created,read,_⟩ := Assign.bind_some_iff.mp evaluated
  exact ⟨u,created,made,read⟩

theorem recover {p h i r} (ok : Evaluated h p i r) (global : h.node globalId = some root)
    (known : Accessible h) (strict : Bool) : ∃ j u, Trace strict p h (produced j) u := by
  obtain ⟨_,_,made,built⟩ := second ok
  obtain ⟨u,setup⟩ := reconstruct global made
  obtain ⟨⟨q,j,t⟩,hit⟩ := ready built _ (constructor_read known setup)
  exact ⟨j,t,exact_iff.mpr (Assign.bind_some_iff.mpr ⟨u,setup_iff.mp setup,
    Assign.bind_some_iff.mpr ⟨(q,j,t),hit,rfl⟩⟩)⟩

theorem same {h p i r} (ok : Evaluated h p i r) (strict : Bool)
    (simple : ∀ name, p.first ≠ .functionDecl name) :
    ∃ t, Trace strict p h (produced i) t ∧ t.heap = r.heap := by
  obtain ⟨u,_,made,_,first,_⟩ := ok
  have setup : prepare h p.first = some u := by
    generalize eq : p.first = x at made ⊢
    cases made with
    | functionDecl => exact (simple _ eq).elim
    | _ => rfl
  rw [program,BlockAbrupt.follow,leading] at first
  dsimp only [Option.bind_eq_bind,Option.bind_some] at first
  obtain ⟨_,hit,done⟩ := Assign.bind_some_iff.mp first
  obtain ⟨⟨q,j,t⟩,built,returned⟩ := Assign.bind_some_iff.mp hit
  cases returned
  have out : (produced j,t.heap) = (produced i,r.heap) := by
    have present := wins (prior p.first) j
    rw [← present]
    exact Option.some.inj done
  cases congrArg Prod.fst out
  exact ⟨t,exact_iff.mpr (Assign.bind_some_iff.mpr ⟨u,setup,
    Assign.bind_some_iff.mpr ⟨(q,i,t),built,rfl⟩⟩),congrArg Prod.snd out⟩

end JsProof.Test262.RegExpStatement.StatementFlow
