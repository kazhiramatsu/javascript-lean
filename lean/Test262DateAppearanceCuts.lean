import Test262DateAppearance

/-!
A replay checkpoint carries only a token offset. Each proof reads
the same full suffix as the original reader and checks the next
offset, the exact syntax rows and their order independently.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateAppearance.Cuts
open JsProof.Test262.Runtime (Tokens)
open ProtoRealm.Read (take)
open GeneratorMeta (unpack)

def batch (input : Inputs) : Nat → Tokens → Option (List Row × Tokens)
  | 0,t => some ([],t)
  | _+1,[] => some ([],[])
  | n+1,t => do
    let (a,t) ← one input t
    let (rs,t) ← batch input n t
    return (a::rs,t)

theorem blockCons (input : Inputs) (n : Nat) (a : Runtime.Token) (t : Tokens) :
    batch input (n+1) (a::t) = (do
      let (x,t) ← one input (a::t)
      let (rs,t) ← batch input n t
      return (x::rs,t)) := rfl

theorem rowsCons (input : Inputs) (n : Nat) (a : Runtime.Token) (t : Tokens) :
    rows input (n+1) (a::t) = (do
      let (x,t) ← one input (a::t)
      return x :: (← rows input n t)) := rfl

theorem join {input : Inputs} {xs ts us rs k n}
    (first : batch input n ts = some (xs,us)) (rest : rows input k us = some rs) :
    rows input (k+n) ts = some (xs ++ rs) := by
  induction n generalizing ts xs with
  | zero => cases first; exact rest
  | succ n ih =>
    cases ts with
    | nil =>
      cases first
      cases k <;> cases rest <;> rfl
    | cons a t =>
      rw [blockCons] at first
      obtain ⟨⟨x,ts⟩,start,first⟩ := unpack first
      obtain ⟨⟨ys,tail⟩,next,first⟩ := unpack first
      cases first
      rw [Nat.add_succ,rowsCons,start]
      change (rows _ _ _ >>= _) = _
      rw [ih next]
      rfl

def assignment (ts : Tokens) :=
  take (proto ++ [.dot,.word "toString",.eq,.word "Object",.dot,
    .word "prototype",.dot,.word "toString",.semi]) ts

def start (ts : Tokens) := (assignment ts).getD ts

def finish (ts : Tokens) (rs : List Row) : Option Program := do
  let assigned := assignment ts
  guard (!rs.isEmpty && rs.all fun r => match r.probe with
    | .tag borrowed _ => borrowed == assigned.isSome
    | _ => true)
  return ⟨assigned.isSome,rs⟩

theorem parsed {input : Inputs} {ts} {p : Program}
    (ran : rows input 64 (start ts) = some p.rows)
    (done : finish ts p.rows = some p) : parseWith input ts = some p := by
  unfold parseWith
  unfold start assignment at ran
  dsimp only
  rw [ran]
  exact done

def width := 4

def mark (total : Nat) : Nat → Tokens → Option (List Nat)
  | 0,_ => some []
  | n+1,t => do
    let (_,u) ← batch calendar width t
    return (if u.isEmpty then 0 else total - u.length) :: (← mark total n u)

def offset : Nat → List Nat → Nat
  | _,[] => 0
  | 0,a::_ => a
  | n+1,_::tail => offset n tail

def cursor (ts : Tokens) (marks : List Nat) : Nat → Tokens
  | 0 => start ts
  | n+1 => match offset n marks with
    | 0 => []
    | i => (start ts).drop i

def pending (p : Program) (i : Nat) := p.rows.drop (width*i)

def Cut (ts : Tokens) (p : Program) (marks : List Nat) (i : Nat) : Prop :=
  (batch calendar width (cursor ts marks i),pending p i) =
    (some ((pending p i).take width,cursor ts marks (i+1)),(pending p i).take width ++ pending p (i+1))

def Seen (ts : Tokens) (p : Program) (marks : List Nat) (i k : Nat) : Prop :=
  rows calendar k (cursor ts marks i) = some (pending p i)

theorem bridge {ts p marks i k}
    (here : Cut ts p marks i) (rest : Seen ts p marks (i+1) k) :
    Seen ts p marks i (k+width) := by
  have first := congrArg Prod.fst here
  have append := congrArg Prod.snd here
  unfold Seen
  change pending p i = _ at append
  rw [append]
  exact join first rest

theorem assembled {ts : Tokens} {p : Program} (marks : List Nat)
    (final : finish ts p.rows = some p)
    (h0 : Cut ts p marks 0)
    (h1 : Cut ts p marks 1)
    (h2 : Cut ts p marks 2)
    (h3 : Cut ts p marks 3)
    (h4 : Cut ts p marks 4)
    (h5 : Cut ts p marks 5)
    (h6 : Cut ts p marks 6)
    (h7 : Cut ts p marks 7)
    (h8 : Cut ts p marks 8)
    (h9 : Cut ts p marks 9)
    (h10 : Cut ts p marks 10)
    (h11 : Cut ts p marks 11)
    (h12 : Cut ts p marks 12)
    (h13 : Cut ts p marks 13)
    (h14 : Cut ts p marks 14)
    (h15 : Cut ts p marks 15)
    (last : Seen ts p marks 16 0) :
    parse ts = some p := by
  have rowsDone : Seen ts p marks 0 64 :=
    bridge h0 (bridge h1 (bridge h2 (bridge h3 (
      bridge h4 (bridge h5 (bridge h6 (bridge h7 (
        bridge h8 (bridge h9 (bridge h10 (bridge h11 (
          bridge h12 (bridge h13 (bridge h14 (bridge h15 last)))))))))))))))
  exact parsed (input := calendar) rowsDone final

end JsProof.Test262.DateAppearance.Cuts
