import Test262SmTargetMethodsInstall

/-!
Separate owners for the object literal, instance prototype and class constructor. New receiver allocations leave all nine callable objects and their property descriptors intact.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTargetMethods
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

open SmSuperSpread (cls)
open ClassBindings (immutable independent)

open SmSuperDispatch (number)

open SmTargetCall (target same loopHead counter Rounds)
open CallTarget (Frame getNewTarget)

def plain : Object := {prototype := some 0}
def proto := TargetSuper.proto (some 0) 5
def ctor (name : String) := TargetSuper.constructor name 0 1 4
def link := Descriptor.data (.object 4) false false false

def assemble (p : Program) (literal parent staticObj : Object) : Store :=
  ⟨FunctionNew.start.nodes ++ [parent,staticObj,literal] ++
    methods p.literal.body ++ methods p.protoGroup.body ++ methods p.statics.body,()⟩

def create (p : Program) : Option Store := do
  let a ← install plain p.literal.body 7 true
  let b ← install proto p.protoGroup.body 10 false
  let c ← install (ctor p.klass) p.statics.body 13 false
  guard (c.own (key "prototype") = some link)
  pure (assemble p a b c)

structure Created (p : Program) (h : Store) : Prop where
  objects : ∃ a b c, Installed plain p.literal.body 7 true a ∧
    Installed proto p.protoGroup.body 10 false b ∧
    Installed (ctor p.klass) p.statics.body 13 false c ∧
    c.own (key "prototype") = some link ∧ h = assemble p a b c

theorem create_iff {p h} : create p = some h ↔ Created p h := by
  constructor
  · intro ok
    obtain ⟨a,lit,ok⟩ := unpack ok
    obtain ⟨b,parent,ok⟩ := unpack ok
    obtain ⟨c,stat,ok⟩ := unpack ok
    obtain ⟨_,prop,ok⟩ := unpack ok
    cases ok
    exact ⟨a,b,c,install_iff.mp lit,install_iff.mp parent,install_iff.mp stat,ScopeEval.allowed prop,rfl⟩
  · rintro ⟨a,b,c,lit,parent,stat,prop,rfl⟩
    exact repack (install_iff.mpr lit) (repack (install_iff.mpr parent)
      (repack (install_iff.mpr stat) (repack (passed prop) rfl)))

structure Owner (h : Store) (i f : Nat) (m : Members) (enumerable : Bool) : Prop where
  members : ∃ o, h.node i = some o ∧ o.own (key m.method) = some (method f enumerable) ∧
    o.own (key m.accessor) = some (paired f enumerable)
  closures : Functions m f h

theorem Owner.kept {h i f m e} (ok : Owner h i f m e) (v : Object) :
    Owner (h.allocate v).2 i f m e := by
  obtain ⟨⟨o,node,own,access⟩,funcs⟩ := ok
  exact ⟨⟨o,Heap.allocate_preserves node _,own,access⟩,funcs.kept _⟩

structure Active (p : Program) (h : Store) : Prop where
  literal : Owner h 6 7 p.literal.body true
  parent : Owner h 4 10 p.protoGroup.body false
  statics : Owner h 5 13 p.statics.body false
  prototype : ∃ c, h.node 5 = some c ∧ c.own (key "prototype") = some link

theorem Created.ready {p h} (ok : Created p h) : Active p h := by
  obtain ⟨a,b,c,lit,parent,stat,prop,rfl⟩ := ok.objects
  exact ⟨⟨⟨a,rfl,lit.member,lit.access⟩,⟨rfl,rfl,rfl⟩⟩,
    ⟨⟨b,rfl,parent.member,parent.access⟩,⟨rfl,rfl,rfl⟩⟩,
    ⟨⟨c,rfl,stat.member,stat.access⟩,⟨rfl,rfl,rfl⟩⟩,⟨c,rfl,prop⟩⟩

theorem Active.kept {p h} (ok : Active p h) (o : Object) : Active p (h.allocate o).2 := by
  obtain ⟨c,node,prop⟩ := ok.prototype
  exact ⟨ok.literal.kept _,ok.parent.kept _,ok.statics.kept _,⟨c,Heap.allocate_preserves node _,prop⟩⟩

theorem Active.read {p h} (ok : Active p h) :
    Get deny h 5 (key "prototype") (.object 5) 1 (.normal (.object 4),h) := by
  obtain ⟨_,node,prop⟩ := ok.prototype
  exact ⟨_,.own node prop,.data⟩

end JsProof.Test262.SmTargetMethods
