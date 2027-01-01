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
    | intro (b : T) (xs : List T) : (∀ e ∈ xs, Item e) → Program (program b xs)
  inductive Item : T → Prop where
    | statement (s : T) : Item (.node "element_stat" [s])
    | function (name args : T) {body : T} : Body body → Item (.node "element_func_decl" [name,args,body])
  inductive Body : T → Prop where
    | body (p src : T) : Program p → Body (.node "funcbody_intro" [p,src])
end

inductive Declaration : T → Prop where
  | intro (name args : T) {body : T} : Body body → Declaration (.node "funcdecl_intro" [name,args,body])

theorem Program.mark {x} (tree : Program x) (strict : T) (labels : List T) :
    Program (annotate strict labels x) := by
  induction tree using Program.rec
    (motive_2 := fun x _ => ∀ s l, Item (annotate s l x))
    (motive_3 := fun x _ => ∀ s l, Body (annotate s l x)) generalizing strict labels with
  | intro b xs _ ih =>
    let f := if (b == yes) then yes else strict
    have shape : annotate strict labels (program b xs) =
        program f (xs.map (annotate f [])) := by
      unfold program
      rw [annotate]
      have choose : (if [b,ls xs].head? == some yes then yes else strict) = f := by
        change (if some b == some yes then yes else strict) = _
        rfl
      simp only [beq_self_eq_true,Bool.true_and,choose]
      change T.node "prog_intro" [f,annotate f [] (ls xs)] = _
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
    exact Item.statement (annotate b [] s)
  | function n args _ ih =>
    rename_i b l
    rw [annotate]
    exact Item.function (annotate b [] n) (annotate b [] args) (ih b [])
  | body p src _ ih =>
    rename_i b l
    rw [annotate]
    exact Body.body _ (annotate b [] src) (ih b [])

end JsProof.JSCert.Typed.Stored
