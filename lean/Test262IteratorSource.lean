import Test262RegExpIteratorClone
import Test262IteratorLookup

/-! Direct creation of one String or RegExp String iterator. Installing
the private brand occurs only after conversion and, for RegExp, cloning
and lastIndex transfer. The empty String wrapper has ordinary immutable
length and a distinct object identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.IteratorObjects
open Objects
open Strings.Iteration (Creates)
open Strings.Composition (text)
open Values (Text)
open StringScripts (World proto)

inductive Source where
  | string (s : Text)
  | boxed
  | regexp (s : Text)
  deriving Repr, Lean.ToExpr

def Source.kind : Source → Kind
  | .string _ | .boxed => .string
  | .regexp _ => .regexp

def Source.input : Source → Text
  | .string s | .regexp s => s
  | .boxed => []

def Kind.base : Kind → ObjectId
  | .string => StringIteration.base
  | .regexp => RegExpIterator.base

def Kind.owner : Kind → ObjectId
  | .string => StringIteration.prototype
  | .regexp => RegExpIterator.prototype

def Kind.nextId : Kind → ObjectId
  | .string => StringIteration.advance.id
  | .regexp => RegExpIterator.nextId

def Kind.functionPrototype : Kind → ObjectId
  | .string => 34
  | .regexp => RegExpIterator.functionPrototype

def Kind.callId : Kind → ObjectId
  | .string => StringIteration.call.id
  | .regexp => RegExpIterator.callId

def Kind.symbolId : Kind → ObjectId
  | .string => 41
  | .regexp => RegExpIterator.symbolId

def Kind.globalId : Kind → ObjectId
  | .string => 36
  | .regexp => RegExpIterator.globalId

def boxedWorld : World :=
  let h := StringIteration.initial
  let (i,u) := h.allocate (proto 13
    [(Assign.lengthKey,.data (.primitive (.number .posZero)) false false false)])
  {u with extra := StringCreation.remember h.extra i (text [])}

def Source.world : Source → World
  | .string _ => StringIteration.initial
  | .boxed => boxedWorld
  | .regexp _ => (RegExpIterator.matcher false).2.heap

inductive Prepared : Source → World → Prop where
  | string : IteratorLookup.Found StringIteration.initial (text s) StringIteration.initial →
      Creates StringCalls.ops StringIteration.initial (text s)
        (.normal (.ready s),StringIteration.initial) →
      Prepared (.string s) StringIteration.initial
  | boxed : StringCreation.Invoked StringIteration.initial ⟨true,.missing⟩
        (.normal (.object i),h) →
      IteratorLookup.Found h (.object i) h →
      Creates StringCalls.ops h (.object i) (.normal (.ready []),h) →
      Prepared .boxed h
  | regexp : RegExpIterator.Cloned .dot s false x → Prepared (.regexp s) x.realm.heap

theorem prepared {x : Source} (ok : Strings.allowed x.input = true) : Prepared x x.world := by
  cases x with
  | string s =>
    exact .string (IteratorLookup.found rfl)
      (Strings.Iteration.string_input (Strings.allowed_iff.mp ok) _ _)
  | boxed =>
    exact .boxed (i := 43) (StringCreation.invoke_iff.mp rfl)
      (IteratorLookup.found rfl) (Strings.Iteration.creates_iff.mp rfl)
  | regexp s =>
    exact .regexp (RegExpIterator.cloned .dot (Strings.allowed_iff.mp ok) false)

end JsProof.Test262.IteratorObjects
