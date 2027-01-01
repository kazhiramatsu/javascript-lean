import FlowClassLineageAllocate

/-! Resolve an operand before advancing to the next argument.
    Every path traverses ordinary data properties in the current heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectLineage.LineageFlow
open Objects
open GeneratorMeta (V key str num flag)
open ObjectBox (Brand)
open Flow.Linear (effect machine sequence fetch insist emit effect_of_implements)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def atom : Atom → Code V
  | .primitive v => .done v
  | .symbol _ => emit fun h =>
      (.symbol h.extra.symbols,{h with extra := {h.extra with symbols := h.extra.symbols+1}})
  | .reference x => .read fun h => fetch (lookup h x) .done
  | .intrinsic x => fetch (builtin x) fun i => .done (.object i)
  | .scriptThis => .done (.object globalId)
  | .literal fs =>
    (data {prototype := objectParent} fs).bind object
  | .array vs =>
    fetch (Arrays.literal (some Brand.array.prototype) (vs.map some)) object
  | .function kind => generate kind

theorem atom_effect (a h) : effect (atom a) h = makeAtom h a := by
  cases a with
  | reference x => rw [atom,effect,makeAtom]; cases lookup h x <;> rfl
  | intrinsic x => rw [atom,makeAtom]; cases builtin x <;> rfl
  | literal fs => rw [atom,sequence,data_effect]; rfl
  | array vs =>
    rw [atom,makeAtom]
    cases Arrays.literal (some Brand.array.prototype) (vs.map some) <;> rfl
  | _ => rfl

def path : V → List Key → Code V
  | v,[] => .done v
  | .object i,k::ks => (load i k).bind fun v => path v ks
  | _,_ => .blocked "member path crossed a primitive"

theorem path_effect (ks v h) : Reads h (path v ks) (fields h v ks) := by
  induction ks generalizing v with
  | nil => rfl
  | cons k ks ih =>
    cases v with
    | object i => exact Reads.bind (loaded i k h) (g := fun x => fields h x ks) ih
    | _ => rfl

def input (v : Operand) : Code V :=
  (atom v.atom).bind fun x => path x v.path

theorem input_effect (v h) : effect (input v) h = operand h v := by
  rw [input,sequence,atom_effect,operand]
  cases makeAtom h v.atom with
  | none => rfl
  | some a =>
    rcases a with ⟨x,t⟩
    have seen := path_effect v.path x t
    unfold Reads at seen
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [seen]
    cases fields t x v.path <;> rfl

def args : List Operand → Code (List V)
  | [] => .done []
  | a::rest => (input a).bind fun x => (args rest).bind fun xs => .done (x::xs)

theorem args_effect (vs h) : effect (args vs) h = arguments h vs := by
  induction vs generalizing h with
  | nil => rfl
  | cons a vs ih =>
    rw [args,sequence,input_effect,arguments]
    cases operand h a with
    | none => rfl
    | some item =>
      rcases item with ⟨x,t⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,ih]
      cases arguments t vs with
      | none => rfl
      | some item => cases item; rfl

end JsProof.Test262.ObjectLineage.LineageFlow
