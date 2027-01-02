import JModelAssignInput

/-! The argument list is visited in source order. A split at any
position exposes the heap after the earlier input expressions. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.AssignVM
open Objects (Heap ObjectId Key Descriptor)
open Test262.Assignments (Locals Realm V)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence fetch insist)
open Flow.Linear.Commands (receipt exact_run)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
variable {h t u : Realm} {i : ObjectId} {k : Key} {v : V}

open Test262.Assignments (Input Assignment)
open Flow.Events (compile)
variable {a : Assignment} {xs ys : List Input}

def ready (v : V) (xs : List Input) : Code (V × List V) :=
  let args := (compile input xs).bind fun vs => .done (v,vs)
  match v with
  | .object id => .read fun h => insist (!h.extra.arrays.contains id) args
  | _ => args

def prepare (a : Assignment) : Code (V × List V) :=
  (input a.target).bind fun v => ready v a.sources

theorem after_target (run : Realm → List Input → Option (List V × Realm))
    (nil : ∀ s, run s [] = some ([],s))
    (cons : ∀ s a rest, run s (a::rest) = do
      let (x,u) ← Input.eval s a
      let (xs,t) ← run u rest
      return (x::xs,t)) (v : V) (h : Realm) (xs : List Input) :
    effect (ready v xs) h = (do
      if let .object i := v then guard (!h.extra.arrays.contains i)
      let (sources,t) ← run h xs
      return (v,sources,t)).map pair := by
  have read := Flow.Linear.Gate.collected input_effect nil cons xs h
  cases v with
  | object i =>
    dsimp only [ready,effect]
    cases (!h.extra.arrays.contains i) with
    | true =>
      change effect (Flow.Plan.bind _ _) h = _
      rw [sequence,read]; cases run h xs <;> rfl
    | false => rfl
  | _ => dsimp only [ready]; rw [sequence,read]; cases run h xs <;> rfl

theorem prepared (a h) : effect (prepare a) h = (Assignment.prepare h a).map pair := by
  rw [prepare,sequence,input_effect,Assignment.prepare]
  cases Input.eval h a.target with
  | none => rfl
  | some p =>
    obtain ⟨v,t⟩ := p
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    apply after_target <;> intros <;> rfl

theorem prepared_iff {vs} : Runs machine (prepare a) h (v,vs) t ↔
    Assignment.prepare h a = some (v,vs,t) := by
  rw [runs_iff,prepared]
  cases a.prepare h with
  | none => constructor <;> intro eq <;> cases eq
  | some p =>
    obtain ⟨v₀,vs₀,s⟩ := p
    constructor <;> intro eq <;> cases eq <;> rfl

theorem ordered {vs} (done : Runs machine (prepare a) h (v,vs) t) :
    ∃ u, Runs machine (input a.target) h v u ∧
      (∀ id, v = .object id → u.extra.arrays.contains id = false) ∧
      Runs machine (compile input a.sources) u vs t := by
  obtain ⟨x,m,first,next⟩ := Runs.bind_iff.mp done
  have used : (∀ id, x = .object id → m.extra.arrays.contains id = false) ∧
      Runs machine ((compile input a.sources).bind fun vals => .done (x,vals)) m (v,vs) t := by
    cases x with
    | object id =>
      change Runs _ (.read _) _ _ _ at next
      rw [runs_iff,effect] at next
      cases eq : m.extra.arrays.contains id with
      | false =>
        rw [eq] at next
        refine ⟨?_,runs_iff.mpr next⟩
        intro _ same
        cases same
        exact eq
      | true => rw [eq] at next; cases next
    | _ => exact ⟨fun _ same => (by cases same),next⟩
  obtain ⟨vals,_,ran,last⟩ := Runs.bind_iff.mp used.2
  cases last
  exact ⟨_,first,used.1,ran⟩

theorem argument {vs x} (done : Runs machine (prepare a) h (v,vs) t)
    (atIndex : a.sources = xs ++ x :: ys) :
    ∃ u before after left z right, Runs machine (input a.target) h v u ∧
      Runs machine (compile input xs) u left before ∧
      Runs machine (input x) before z after ∧
      Runs machine (compile input ys) after right t ∧
      vs = left ++ z :: right ∧ left.length = xs.length := by
  obtain ⟨u,head,_,args⟩ := ordered done
  rw [atIndex] at args
  obtain ⟨left,before,_,start,tail,rfl⟩ := Flow.Events.append.mp args
  obtain ⟨z,after,right,ran,last,rfl⟩ := Flow.Events.cons.mp tail
  exact ⟨_,_,_,_,_,_,head,start,ran,last,rfl,Flow.Events.length start⟩

end JsProof.JSCert.Registered.AssignVM
