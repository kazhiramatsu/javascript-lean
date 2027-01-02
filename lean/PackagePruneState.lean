import PackagePrune

/-!
The same concrete machine states run on both programs. Check not only
the current expression but also every pending branch, call and argument.
Calls in the history still name declarations in the restricted program.
-/
set_option backward.match.sparseCases false

namespace JsProof.PackagePrune
open Package

def Kept (keep : List String) (tr : History) : Prop :=
  ∀ c ∈ tr, c.name ∈ keep

def Saved (keep : List String) : Frame → Prop
  | .neg | .right .. => True
  | .left _ b _ | .bind _ b _ => closed keep b = true
  | .branch a b _ => closed keep a = true ∧ closed keep b = true
  | .arg f _ rest _ => f.name ∈ keep ∧ closed keep f.body = true ∧ closedArgs keep rest = true

def Pending (keep : List String) : Stack → Prop
  | [] => True
  | fr :: k => Saved keep fr ∧ Pending keep k

def Live (keep : List String) : State → Prop
  | .eval _ e k tr => closed keep e = true ∧ Pending keep k ∧ Kept keep tr
  | .resume _ k tr => Pending keep k ∧ Kept keep tr

variable {p : Program} {keep : List String} {x : String} {f : Function} {s t : State}
  {source : Image} {subpath : String}

theorem Kept.push {tr : History} {c : Invocation} (log : Kept keep tr)
    (mem : c.name ∈ keep) : Kept keep (c :: tr) := by
  intro actual used
  cases used with
  | head => exact mem
  | tail _ old => exact log _ old

theorem Live.history (live : Live keep s) : Kept keep s.history := by
  cases s with
  | eval => exact live.2.2
  | resume => exact live.2

theorem tick_eq (p : Program) (live : Live keep s) : tick (program p keep) s = tick p s := by
  cases s with
  | eval env e k tr =>
    cases e with
    | call name pos args =>
      have mem : name ∈ keep := retained_iff.mp (Bool.and_eq_true_iff.mp live.1).1
      rw [tick,tick,lookup_kept mem]
    | _ => rfl
  | resume out k tr => cases k <;> cases out <;> rfl

theorem step_iff_of_live (live : Live keep s) :
    Step (program p keep) s t ↔ Step p s t := by
  rw [tick_spec,tick_spec,tick_eq p live]

theorem Checked.start_live (ok : Checked source subpath keep)
    (hit : lookup (view source subpath keep).graph.program x = some f) (args : Args) :
    Live keep (start f args) :=
  ⟨ok.body hit,trivial,fun _ mem => nomatch mem⟩

private theorem canEnter (ok : Checked source subpath keep)
    (hit : lookup source.graph.program x = some f) (ret : retained keep x = true) :
    f.name ∈ keep ∧ closed keep f.body = true := by
  have mem := retained_iff.mp ret
  have eq : f.name = x :=
    of_decide_eq_true (List.find?_some (p := fun a : Function => a.name == x) hit)
  exact ⟨eq.symm ▸ mem,ok.body (ok.lookup_iff.mpr ⟨mem,hit⟩)⟩

theorem Checked.preserve (ok : Checked source subpath keep) (live : Live keep s)
    (edge : Step source.graph.program s t) : Live keep t := by
  cases edge with
  | lit | var => exact live.2
  | neg => exact ⟨live.1,⟨trivial,live.2.1⟩,live.2.2⟩
  | bin | bind =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp live.1
    exact ⟨first,⟨rest,live.2.1⟩,live.2.2⟩
  | cond =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp live.1
    exact ⟨first,⟨Bool.and_eq_true_iff.mp rest,live.2.1⟩,live.2.2⟩
  | call hit =>
    obtain ⟨mem,body⟩ := canEnter ok hit (Bool.and_eq_true_iff.mp live.1).1
    exact ⟨body,live.2.1,live.2.2.push mem⟩
  | firstArg hit =>
    obtain ⟨ret,args⟩ := Bool.and_eq_true_iff.mp live.1
    obtain ⟨mem,body⟩ := canEnter ok hit ret
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp args
    exact ⟨first,⟨⟨mem,body,rest⟩,live.2.1⟩,live.2.2⟩
  | nextArg =>
    obtain ⟨mem,body,args⟩ := live.1.1
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp args
    exact ⟨first,⟨⟨mem,body,rest⟩,live.1.2⟩,live.2⟩
  | enterBody =>
    obtain ⟨mem,body,_⟩ := live.1.1
    exact ⟨body,live.1.2,live.2.push mem⟩
  | localValue | andNext | orNext => exact ⟨live.1.1,live.1.2,live.2⟩
  | strict => exact ⟨live.1.1,⟨trivial,live.1.2⟩,live.2⟩
  | yes => exact ⟨live.1.1.1,live.1.2,live.2⟩
  | no => exact ⟨live.1.1.2,live.1.2,live.2⟩
  | negative | andSkip | orSkip | apply | abrupt => exact ⟨live.1.2,live.2⟩

end JsProof.PackagePrune
