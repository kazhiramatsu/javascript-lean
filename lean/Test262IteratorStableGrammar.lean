import Test262IteratorStableSyntax

/-!
A single reader serves whole-input parsing and independent local
checks. Setup precedes a mandatory writer and the optional declarations.
Require at least one actual observation and one final loop delimiter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Fixed SetRead)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar conversion load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image Site owner extent span)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial operations emitted)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site name)
open Assign (lengthKey indexKey)

variable {δ α : Type}

structure Grammar (δ α : Type) where
  decl : Reader δ
  query : Reader α

def Grammar.one (g : Grammar δ α) : Reader (Part δ α) := fun t => do
  if let some (s,t) := Read.setup t then return (.setup s,t)
  if let some (m,t) := Read.mutation t then return (.stmt (.mutate m),t)
  if let some t := take [.rc] t then return (.close,t)
  if let some (d,t) := g.decl t then return (.decl d,t)
  let (q,t) ← g.query t
  return (.stmt (.observe q),t)

def Grammar.read (g : Grammar δ α) (s : String) : Option (Part δ α) := do
  let .ok ts := lexAll s | none
  let (item,[]) ← g.one ts | none
  return item

def Grammar.parts (g : Grammar δ α) : Nat → Tokens → Option (List (Part δ α))
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (p,t) ← g.one t
    return p::(← g.parts n t)

def statements : List (Part δ α) → Option (List (Action α))
  | [.close] => some []
  | .stmt a::more => (statements more).map (a::·)
  | _ => none

def declarations : List (Part δ α) → List δ × List (Part δ α)
  | .decl d::more =>
    let (rest,tail) := declarations more
    (d::rest,tail)
  | xs => ([],xs)

def Action.isObservation : Action α → Bool
  | .observe _ => true
  | _ => false

def assemble (items : List (Part δ α)) : Option (Module δ α) := do
  let .setup s :: .stmt (.mutate (.fill w)) :: rest := items | none
  let (ds,tail) := declarations rest
  let actions ← statements tail
  guard (actions.any Action.isObservation)
  return ⟨s,ds,.mutate (.fill w)::actions⟩

def Grammar.parse (g : Grammar δ α) (t : Tokens) : Option (Module δ α) := do
  assemble (← g.parts 512 t)

def Setup.valid (s : Setup) :=
  decide (s.initial ≤ 8) &&
  IteratorRegrow.names.all (fun x => decide ((s.views.get x).endPos ≤ s.initial))

structure Setup.Ready (s : Setup) : Prop where
  size : s.initial ≤ 8
  receiver : ∀ x e, ((s.views.get x).view e).offset % e.bytes = 0 ∧
    ((s.views.get x).view e).Fits (s.initial*e.bytes)

theorem Setup.ready {s : Setup} (ok : s.valid = true) : s.Ready := by
  rw [Setup.valid,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all] at ok
  exact ⟨ok.1,fun x e => IteratorResize.construct
    (of_decide_eq_true (ok.2 x (IteratorRegrow.listed x))) e⟩
end JsProof.Test262.IteratorStable
