import FlowLinear
import Test262ChainFlowRun

/-!
Compile the parameterized Test262 chain semantics one link at a time.
Only the four language-specific hooks are parameters. The compiled
program retains the reference or the cut marker and threads the heap
through abrupt exits as well as successful calls.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.ChainFlow.Machine
open GeneratorMeta (V)
open Objects (Heap Outcome)
open Objects.Compound (chain)
open Flow.Linear (effect sequence action)
variable {S I A B C : Type}

abbrev Code (S B : Type) := Flow.Linear.Code (Heap S) (Objects.Completion B)

def proceed (x : Code S B) (k : B → Code S C) : Code S C :=
  x.bind fun
    | .normal a => k a
    | .typeError => .done .typeError
    | .throwValue v => .done (.throwValue v)

theorem joined (x : Code S B) (k : B → Code S C) (h : Heap S) :
    effect (proceed x k) h = chain (effect x h) (fun v t => effect (k v) t) := by
  rw [proceed,sequence]
  cases effect x h with
  | none => rfl
  | some pair => obtain ⟨tag,t⟩ := pair; cases tag <;> rfl

structure Methods (S I A : Type) where
  read : V → V → V → Code S V
  index : I → Code S V
  arguments : A → Code S (List V)
  invoke : V → V → List V → Code S V

def Methods.ofOps (ops : Ops S I A) : Methods S I A where
  read b k r := .action (fun h => ops.read h b k r) "chain property"
  index i := .action (fun h => ops.index h i) "chain computed key"
  arguments a := .action (fun h => ops.arguments h a) "chain arguments"
  invoke f r vs := .action (fun h => ops.invoke h f r vs) "chain call"

structure Implements (code : Methods S I A) (ops : Ops S I A) : Prop where
  read : ∀ h b k r, effect (code.read b k r) h = ops.read h b k r
  index : ∀ h i, effect (code.index i) h = ops.index h i
  arguments : ∀ h a, effect (code.arguments a) h = ops.arguments h a
  invoke : ∀ h f r vs, effect (code.invoke f r vs) h = ops.invoke h f r vs

theorem of_ops (ops : Ops S I A) : Implements (Methods.ofOps ops) ops :=
  ⟨fun _ _ _ _ => action ..,fun _ _ => action ..,fun _ _ => action ..,fun _ _ _ _ => action ..⟩

def get (code : Methods S I A) : Place → Code S V
  | .value v => .done (.normal v)
  | .property b k r => code.read b k r
  | .cut => .done (.normal .undef)

def applyLink (code : Methods S I A) (p : Place) (v : V) : Action I A → Code S Place
  | .index i => proceed (code.index i) fun raw => .done (.normal (.property v raw v))
  | .apply a => proceed (code.arguments a) fun vs =>
    proceed (code.invoke v p.thisValue vs) fun y => .done (.normal (.value y))

def link (code : Methods S I A) (p : Place) : Link I A → Code S Place
  | .group => .done (.normal p.group)
  | .next b a =>
    if p.cutOff then .done (.normal .cut) else
    proceed (get code p) fun v =>
      if b && ValueChoice.nullish v then .done (.normal .cut) else applyLink code p v a

variable {code : Methods S I A} {ops : Ops S I A}

theorem read_eq (ok : Implements code ops) (h : Heap S) (p : Place) :
    effect (get code p) h = load ops h p := by
  cases p with
  | property => exact ok.read ..
  | _ => rfl

theorem applied_eq (ok : Implements code ops) (h : Heap S) (p : Place) (v : V) (a : Action I A) :
    effect (applyLink code p v a) h = perform ops p v h a := by
  cases a with
  | index =>
    rw [applyLink,joined,ok.index,perform]
    rfl
  | apply args =>
    rw [applyLink,joined,ok.arguments,perform]
    unfold chain
    cases ops.arguments h args with
    | none => rfl
    | some pair =>
      obtain ⟨tag,t⟩ := pair
      cases tag with
      | normal vs =>
        change effect (proceed (code.invoke v p.thisValue vs) _) t = _
        rw [joined,ok.invoke]
        rfl
      | _ => rfl

theorem link_eq (ok : Implements code ops) (h : Heap S) (p : Place) (l : Link I A) :
    effect (link code p l) h = step ops h p l := by
  cases l with
  | group => rfl
  | next b a =>
    rw [link,step]
    cases p.cutOff with
    | true => rfl
    | false =>
      change effect (proceed (get code p) _) h = _
      rw [joined,read_eq ok]
      unfold chain
      cases load ops h p with
      | none => rfl
      | some pair =>
        obtain ⟨tag,u⟩ := pair
        cases tag with
        | normal x =>
          change effect (if b && ValueChoice.nullish x then _ else _) u =
            if b && ValueChoice.nullish x then some (.normal .cut,u) else perform ops p x u a
          cases b && ValueChoice.nullish x with
          | true => rfl
          | false => exact applied_eq ok u p x a
        | _ => rfl

end JsProof.Test262.ChainFlow.Machine
