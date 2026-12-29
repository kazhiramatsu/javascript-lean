import Test262DescriptorFactoryAttach

set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorFactory
open Objects
open DescriptorScripts (Store State Body V)
open Values (Text)

inductive Item where
  | regular (s : DescriptorScripts.Statement)
  | factory (x : String) (field : Text) (body : Body)
  | apply (r : Request)
  deriving Repr, Lean.ToExpr

def reserve (h : Store) : Item → Store
  | .regular s => DescriptorScripts.declared h s
  | _ => h

def start (items : List Item) : World :=
  ⟨items.foldl reserve DescriptorScripts.fresh,[]⟩

def step (strict helper : Bool) (w : World) : Item → Option World
  | .regular s => do return { w with heap := ← DescriptorScripts.step strict helper w.heap s }
  | .factory x field body => install w x field body
  | .apply r => transfer w r

inductive Advances (strict helper : Bool) (w : World) : Item → World → Prop where
  | regular {s t} : DescriptorScripts.Acts strict helper w.heap s t →
      Advances strict helper w (.regular s) { w with heap := t }
  | factory {x k b z} : install w x k b = some z →
      Advances strict helper w (.factory x k b) z
  | apply {r z} : Transfer w r z → Advances strict helper w (.apply r) z

def run (strict helper : Bool) (w : World) : List Item → Option World
  | [] => some w
  | item :: rest => do run strict helper (← step strict helper w item) rest

inductive Steps (strict helper : Bool) : World → List Item → World → Prop where
  | done {w} : Steps strict helper w [] w
  | next {w u z a tail} : Advances strict helper w a u → Steps strict helper u tail z →
      Steps strict helper w (a::tail) z

variable {strict helper : Bool} {w z : World} {item : Item} {p : List Item}

theorem step_iff : step strict helper w item = some z ↔ Advances strict helper w item z := by
  constructor
  · cases item with
    | regular s =>
      intro ok
      rw [step] at ok
      obtain ⟨t,ran,eq⟩ := Assign.bind_some_iff.mp ok
      cases eq
      exact .regular (DescriptorScripts.step_iff.mp ran)
    | factory => exact Advances.factory
    | apply => exact fun ok => .apply (transfer_iff.mp ok)
  · intro yes
    cases yes with
    | regular ran => rw [step,DescriptorScripts.step_iff.mpr ran];rfl
    | factory made => exact made
    | apply read => exact transfer_iff.mpr read

theorem run_iff : run strict helper w p = some z ↔ Steps strict helper w p z := by
  induction p generalizing w with
  | nil =>
    constructor
    · intro ok;cases ok;exact .done
    · intro ok;cases ok;rfl
  | cons c cs ih =>
    rw [run,Option.bind_eq_bind,Assign.bind_some_iff]
    constructor
    · rintro ⟨u,ran,tail⟩
      exact .next (step_iff.mp ran) (ih.mp tail)
    · intro ok
      cases ok with
      | next left right => exact ⟨_,step_iff.mpr left,ih.mpr right⟩

theorem Steps.unique {other} (a : Steps strict helper w p z) (b : Steps strict helper w p other) :
    z = other := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Test262.DescriptorFactory
