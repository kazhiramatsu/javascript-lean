import JSiteTypedLayout

/-!
A declaration may contain a program with further declarations. Closing
the three cases together ensures that extracting a body, collecting the
next layer of declarations and applying add_infos_prog any number of
times still permits a strictness read. Statements are opaque here.
-/
namespace JsProof.JSCert.Typed.Stored
open Concrete Total
set_option maxRecDepth 16000
set_option maxHeartbeats 3300000
set_option Elab.async false
set_option backward.match.sparseCases false

mutual
  inductive Program : T → Prop where
    | intro (b : Bool) (xs : List T) : (∀ e ∈ xs, Item e) → Program (program (flag b) xs)
  inductive Item : T → Prop where
    | statement (s : T) : Item (.node "element_stat" [s])
    | function (name args : T) {body : T} : Body body → Item (.node "element_func_decl" [name,args,body])
  inductive Body : T → Prop where
    | body (p src : T) : Program p → Body (.node "funcbody_intro" [p,src])
end

inductive Declaration : T → Prop where
  | intro (name args : T) {body : T} : Body body → Declaration (.node "funcdecl_intro" [name,args,body])

theorem Program.mark {x} (tree : Program x) (strict : Bool) (labels : List T) :
    Program (annotate (flag strict) labels x) := by
  induction tree using Program.rec
    (motive_2 := fun x _ => ∀ s l, Item (annotate (flag s) l x))
    (motive_3 := fun x _ => ∀ s l, Body (annotate (flag s) l x)) generalizing strict labels with
  | intro b xs _ ih =>
    let f := b || strict
    have shape : annotate (flag strict) labels (program (flag b) xs) =
        program (flag f) (xs.map (annotate (flag f) [])) := by
      unfold program
      rw [annotate]
      have choose : (if [flag b,ls xs].head? == some yes then yes else flag strict) = flag f := by
        cases b <;> rfl
      simp only [beq_self_eq_true,Bool.true_and,choose]
      change T.node "prog_intro" [flag f,annotate (flag f) [] (ls xs)] = _
      unfold ls
      rw [annotate]
      rfl
    rw [shape]
    apply Program.intro
    intro e mem
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp mem
    exact ih v h f []
  | statement s =>
    rename_i b l
    rw [annotate]
    exact Item.statement (annotate (flag b) [] s)
  | function n args _ ih =>
    rename_i b l
    rw [annotate]
    exact Item.function (annotate (flag b) [] n) (annotate (flag b) [] args) (ih b [])
  | body p src _ ih =>
    rename_i b l
    rw [annotate]
    exact Body.body _ (annotate (flag b) [] src) (ih b [])

end JsProof.JSCert.Typed.Stored
