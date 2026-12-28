import Test262RegExpQuoteCompile

/-! A fresh realm and an intrinsic direct eval reference. Evaluate
the original literal or constructor, then read its inherited source
accessor with that exact receiver. The rendering policy remains a
parameter throughout. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpQuote
open Objects
open Values (Text)
open RegExpDisplay (Original Render Slots calls)
open RegExpNameCreate (Source Compiler create Created created)
open RegExpMatch (resolve Resolved resolved Lookup)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpTemplate (Frame path)
open StringScripts (World getter proto)
open StringFlags (prototype)
open RegExpSource (fn native available)

def evalId := RegExpSource.initial.heap.nodes.length
def evalRef : Lookup := ⟨globalId,key "eval",.object evalId⟩
def initial : World :=
  let h := RegExpSource.initial.heap
  let root := (h.node globalId).getD {}
  ((h.setNode globalId (root.put (key "eval") (BoxedBrand.link evalId))).allocate
    (proto functionPrototype)).2

theorem intrinsic :
    evalRef.Read initial ∧ Resolved initial (path false) ∧
    (initial.node prototype).bind (·.own RegExpConstructor.sourceKey) =
      some (RegExpDisplay.descriptor fn) :=
  ⟨RegExpMatch.Lookup.read rfl,resolved rfl,rfl⟩

structure Family (α : Type) where
  compile : Text → Text → Option α
  layout : α → RegExpNames.Program

variable {α : Type}

def Family.reader (f : Family α) : Compiler := fun s flags =>
  (f.compile s flags).map f.layout

def original (s : Source) : Original := ⟨s.args.pattern,s.args.code⟩

def slots (i : ObjectId) (s : Source) : Slots :=
  fun j => if i = j then some (original s) else none

def origin (f : Family α) (s : Source) (h : World) : Option (α × World) := do
  if evalRef.check h then
    let p ← f.compile s.args.pattern s.args.code
    let (x,t) ← create f.reader s h
    if native t x.id && (resolve t (path true) && Strings.allowed s.args.code) then
      return (p,t)
    else none
  else none

structure Origin (f : Family α) (s : Source) (h : World) (p : α) (t : World) : Prop where
  callee : evalRef.Read h
  compiled : f.compile s.args.pattern s.args.code = some p
  first : ∃ x, Created f.reader s h x t ∧ x.pattern = f.layout p ∧
    ∀ render : Render, Get (calls prototype fn (slots x.id s) render getter) t x.id
      RegExpConstructor.sourceKey (.object x.id) 3 (.normal (.primitive (.text (render (original s)))),t)
  literal : resolve t (path true) = true
  flags : Strings.allowed (original s).flags = true

theorem formed (ok : origin f s h = some (p,t)) : Origin f s h p t := by
  unfold origin at ok
  split at ok
  next name =>
    obtain ⟨q,parsed,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨x,u⟩,fresh,done⟩ := Assign.bind_some_iff.mp rest
    dsimp only at done
    split at done
    next yes =>
      cases done
      obtain ⟨access,other⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨ctor,flags⟩ := Bool.and_eq_true_iff.mp other
      have made := created fresh
      have shape := made.code
      rw [Family.reader,parsed] at shape
      exact ⟨RegExpMatch.Lookup.read name,parsed,
        ⟨x,made,(Option.some.inj shape).symm,fun render =>
          RegExpDisplay.inherited (ite_eq_left rfl) (available access) render getter⟩,ctor,flags⟩
    next => cases done
  next => cases ok

end JsProof.Test262.RegExpQuote
