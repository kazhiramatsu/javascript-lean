import Test262ErmSync
import Test262LexicalInitAttempt

/-!
ReferenceError before Call. Both modes and all continuations share the same failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmAdopt
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family load gate Reads load_iff)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame Env resolve hooks)
open ErmOrder (Method)
open ErmLocal (runLocal local_trace stack useName)

open ErmSync (log compare)

abbrev lex := ErmFlow.lex

/-- The local and script name lists include both functions and lexical
    cells, including those that would still be uninitialized. -/
def unresolved (name : String) (locals script : List String) (h : World) : Option World := do
  guard (locals.contains name = false)
  guard (script.contains name = false)
  guard (Realm.names.contains name = false)
  let .none ← Objects.search h 2 (key name) h.nodes.length | none
  guard (load .sync h 2 "ReferenceError" = some (.object 21))
  pure h

def locate (name : String) (names : List String) (i : AsyncNamedScope.Cell LexicalInit.Site) :=
  if names.contains name then some i else none

def read (name : String) (locals script : List String) (a b : AsyncNamedScope.Cell LexicalInit.Site)
    (strict : Bool) (s : LexicalInit.Store) :=
  LexicalInit.access strict [locate name locals a,locate name script b] .read s

/-- If a callee or argument read fails, subsequent evaluation does not
    get the opportunity to invoke its continuation. -/
def evaluate (name : String) (locals script : List String) (a b : AsyncNamedScope.Cell LexicalInit.Site)
    (strict : Bool) (s : LexicalInit.Store) (tail : ForOf.Lexical.Atom → LexicalInit.Store →
      Option LexicalInit.Outcome) : Option LexicalInit.Outcome := do
  let (r,t) ← read name locals script a b strict s
  match r with
  | .error e => pure (.error e,t)
  | .ok v => tail v t

structure Unresolved (name : String) (locals script : List String) (h t : World) : Prop where
  absent : locals.contains name = false ∧ script.contains name = false ∧ Realm.names.contains name = false
  global : Search h 2 (key name) h.nodes.length none
  constructor : Reads .sync h 2 "ReferenceError" (.object 21)
  retained : t = h
  beforeCall : ∀ a b strict s tail, LexicalInit.throws .reference
    (evaluate name locals script a b strict s tail) = some (.unresolvable,s)

theorem early {name locals script h t} (ok : unresolved name locals script h = some t) :
    Unresolved name locals script h t := by
  obtain ⟨_,localMiss,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,lexMiss,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,hostMiss,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨hit,search,rest⟩ := Assign.bind_some_iff.mp rest
  cases hit with
  | some => cases rest
  | none =>
    obtain ⟨_,ctor,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    refine ⟨⟨gate.mp localMiss,gate.mp lexMiss,gate.mp hostMiss⟩,search_iff.mpr search,
      load_iff.mp (gate.mp ctor),rfl,?_⟩
    intro a b strict s tail
    unfold evaluate read locate
    rw [gate.mp localMiss, gate.mp lexMiss]
    rfl

end JsProof.Test262.ErmAdopt
