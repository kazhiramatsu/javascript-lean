import Test262SmSuperOrderRead

/-!
Capture the active constructor, execute Object.setPrototypeOf(child, null), and still construct the original ordinary function with child as newTarget. The construction reads its actual post-mutation prototype data property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperOrder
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
open SmSuperDispatch (Plan Error Arguments Changed update update_iff sin ops lookup)
open FunctionNew (ordinary)

def plan (child : Nat) : Plan :=
  ⟨child,fun i => if i = 6 then some true else if i = sin then some false else none,
    TargetSuper.build TargetSuper.noBody⟩

def declared (p : Program) : Store :=
  (ordinary (ordinary SmSuperDispatch.initial.heap p.parent 0).2 p.error 0).2

def first (p : Program) : Store := TargetSuper.fresh ⟨6,some 5⟩ p.switched 0 (declared p)

def move : Arguments := fun s =>
  match update s.heap 10 none with
  | none => (.error .outside,s)
  | some t => (.ok [.object 10],{s with heap:=t})

def moved (p : Program) : Store :=
  -- Normal form for the post-write heap. Switch.argument checks the
  -- actual mutation against this allocation-shaped presentation.
  let h := ((declared p).allocate (TargetSuper.proto (some 5) 10)).2
  (h.allocate {TargetSuper.constructor p.switched 0 6 9 with prototype:=none}).2

def after (p : Program) : Store :=
  ((moved p).allocate (FunctionNew.Base.fresh 0 (.object 9))).2

-- The captured constructor is passed to construct even if evaluation of
-- its arguments removed the current link from the active class.
theorem captured {p : Plan} {s f args xs t n i u}
    (read : SmSuperDispatch.lookup p s = (.ok f,s))
    (evaluated : (args : Arguments) s = (.ok xs,t))
    (yes : p.classify f = some true) (unset : t.bound = none)
    (made : p.construct t.heap f xs n = some (i,u)) :
    SuperCall.Evaluates (ops p args) n s (.normal i,⟨u,some i⟩) := by
  have gate : (ops p args).constructor f = true := by
    change (p.classify f).getD false = true
    rw [yes];rfl
  have construct : (ops p args).construct t f xs n = (.ok i,⟨u,none⟩) := by
    change SmSuperDispatch.build p t f xs n = _
    rw [SmSuperDispatch.build,made]
    cases t
    cases unset
    rfl
  exact .normal read evaluated gate construct rfl rfl

structure Switch (p : Program) : Prop where
  selected : TargetSuper.extendsFrom (declared p) 6 5
  before : SmSuperDispatch.lookup (plan 10) ⟨first p,none⟩ = (.ok 6,⟨first p,none⟩)
  argument : Changed (first p) 10 none (moved p)
  parent : (moved p).node 10 = some {TargetSuper.constructor p.switched 0 6 9 with prototype:=none}
  stable : (moved p).node 9 = (first p).node 9
  proto : Get deny (moved p) 10 (key "prototype") (.object 10) 1 (.normal (.object 9),moved p)
  built : FunctionNew.Base.Constructed deny FunctionNew.noop 0 10 11 (moved p)
    (.normal (.object 11),after p)
  runs : SuperCall.Evaluates (ops (plan 10) move) 10 ⟨first p,none⟩ (.normal 11,⟨after p,some 11⟩)
  identity : (after p).node 11 = some (FunctionNew.Base.fresh 0 (.object 9))

theorem switched (p : Program) : Switch p := by
  have op : Changed (first p) 10 none (moved p) := update_iff.mp rfl
  have read : SmSuperDispatch.lookup (plan 10) ⟨first p,none⟩ = (.ok 6,⟨first p,none⟩) := rfl
  have args : move ⟨first p,none⟩ = (.ok [.object 10],⟨moved p,none⟩) := rfl
  exact ⟨TargetSuper.heritage rfl,read,op,rfl,op.other (by decide),get_iff.mpr rfl,
    FunctionNew.Base.construct_iff.mp rfl,captured read args rfl rfl rfl,rfl⟩

end JsProof.Test262.SmSuperOrder
