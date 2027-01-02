import FlowAnnexLocalCell

/-!
Sloppy direct eval creates a configurable alias. An ordinary Script
declaration uses a nonconfigurable global property. In both cases
the copied function comes from the block's own lexical initialization.
Strict direct eval keeps this binding private.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexRealmComposition
open Objects Flow.Linear
open AnnexEval (V Literal)
open GeneratorMeta (num key str ascii)
open AnnexRealm (Env Answer initial prior name functionValue lexicalSite blockSite canDeclare
  reserveGlobal boundGlobal)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {s t : Env} {v w : V} {strict : Bool} {result : Answer}


open AnnexLocalComposition (create load)
open AnnexEvalComposition (declare overwrite)

def block : Code Object V :=
  (isolate AnnexOverwrite.realm.functions
      (GeneratorMetaComposition.ordinary "test262Fn")).bind fun made =>
    (isolate [] ((create blockSite (.object made.1)).bind fun _ =>
      load blockSite)).bind fun bound => .done bound.1

theorem block_eq (g : Object) : effect block g = some (functionValue,g) := by
  rw [block,sequence,isolate_eq,GeneratorMetaComposition.ordinary_eq]
  rfl

def install (publish deletable : Bool) : Code Object Unit :=
  (if publish then declare name deletable else (.done () : Code Object Unit)).bind fun _ =>
    block.bind fun v => if publish then overwrite "test262Fn" v else .done ()

theorem install_eq (publish deletable : Bool) (g : Object) :
    store (install publish deletable) g =
      (do let before ← if publish then LexicalDynamic.declare g name deletable else some g
          let v ← AnnexRealm.block
          if publish then AnnexEval.overwrite before "test262Fn" v else pure before) := by
  rw [install,store_then,AnnexRealm.ordinary.1]
  cases publish with
  | false => rfl
  | true =>
    change (store (declare name deletable) g >>= store
      (block.bind fun v => overwrite "test262Fn" v)) =
      (LexicalDynamic.declare g name deletable >>= fun u => AnnexEval.overwrite u "test262Fn" functionValue)
    rw [AnnexEvalComposition.declare_eq]
    apply continue_eq
    intro before
    rw [store_continue (block_eq _),AnnexEvalComposition.overwrite_eq]

def visible : Projection Object Env :=
  projection Env.visible (fun s g => {s with visible := g})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def setup (strict : Bool) := visible.lift id (install (!strict) true)

theorem setup_eq (strict : Bool) :
    store (setup strict) initial = AnnexRealm.setup strict := by
  rw [setup,AnnexEvalComposition.lift_store,install_eq]
  cases strict <;> rfl

theorem setup_iff : Trace (setup strict) initial () t ↔ AnnexRealm.setup strict = some t := by
  rw [Trace,store_trace,setup_eq]

theorem initial_trace (strict : Bool) : Trace (setup strict) initial () (prior strict) :=
  setup_iff.mpr (AnnexRealm.first strict).1

end JsProof.Test262.AnnexRealmComposition
