import FlowClassRegExpStatementSetup

/-! In an empty class declaration the immutable inner name and the mutable
    outer name remain unresolved until initialization, even with a same-name
    property on the enclosing global object. -/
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

open TopLevel (Env)

def lexical (w : Bool) : TopLevel.Kind := if w then .mutable else .constant

def emptyName (root : Object) (k : Key) (w : Bool) : TopLevel.Env :=
  TopLevel.Env.push ⟨root,[]⟩ k ⟨none,w⟩

def declareName (strict : Bool) (root : Object) (k : Key) (w : Bool) : Code TopLevel.Env :=
  .read fun _ => fetch (TopLevel.Env.declare ⟨root,[]⟩ (.script strict) k (lexical w)) .done

theorem declared (strict root k w h) :
    effect (declareName strict root k w) h = some (emptyName root k w,h) := by
  cases w <;> rfl

theorem missing (strict root k w) :
    (emptyName root k w).read (.script strict) k = none :=
  TopLevel.read_head ..

def initializeName (e : TopLevel.Env) (k : Key) (i : ObjectId) : Code TopLevel.Env :=
  .read fun _ => fetch (e.initialize k (.object i)) .done

theorem assigned (root k w i h) :
    effect (initializeName (emptyName root k w) k i) h =
      some ((emptyName root k w).push k ⟨some (.object i),w⟩,h) := by
  rw [initializeName,effect,emptyName,TopLevel.initialize_head]
  rfl

theorem accessible (strict root k w i) :
    ((emptyName root k w).push k ⟨some (.object i),w⟩).read (.script strict) k =
      some (.object i) :=
  TopLevel.read_head ..

def classBody (strict : Bool) (name : String) : Code Unit :=
  .read fun h =>
    let k := key name
    (declareName strict ((h.node globalId).getD {}) k true).bind fun outer =>
    (declareName strict {} k false).bind fun inner =>
    (makePair name false).bind fun ids =>
    (initializeName inner k ids.1).bind fun _ =>
    (initializeName outer k ids.1).bind fun _ => .done ()

theorem class_effect (strict name h) :
    effect (classBody strict name) h = some ((),state h (.classDecl name)) := by
  rw [classBody,effect]
  dsimp only
  rw [sequence,declared]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,declared]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,pair_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,assigned]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,assigned]
  rfl

end JsProof.Test262.RegExpStatement.StatementFlow
