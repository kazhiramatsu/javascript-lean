import Test262RegExpNameMatchSource

/-! Check the original parser on every suffix and fuel surplus.
The proposed heap suffix and lexical bindings are untrusted data.
Kernel checks require exact equality with the original transition. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameParts
open RegExpNameMatch (Header Statement Store execute rows beginScript)
open RegExpNameScan (Tokens)

structure Delta where
  nodes : List Objects.Object
  locals : Objects.TopLevel.Versions
  deriving Lean.ToExpr

structure Block where
  source : Slice
  rows : List Statement
  change : Delta
  deriving Lean.ToExpr

def extend (w : Store) (d : Delta) : Store :=
  ⟨{w.world with nodes := w.world.nodes ++ d.nodes},d.locals ++ w.locals⟩

def start (h : Header) : Store :=
  (beginScript h).getD ⟨RegExpNameMatch.initial,[]⟩

def body : List Block → List Statement
  | [] => []
  | b :: bs => b.rows ++ body bs

def lead : List Statement → Option (List Statement) → Option (List Statement)
  | [],result => result
  | x :: xs,result => do return x :: (← lead xs result)

theorem lead_some (xs ys : List Statement) : lead xs (some ys) = some (xs ++ ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [lead,ih];rfl

structure Opening (intro : Slice) (d : Header) : Prop where
  source : Valid true intro
  header : (fun tail => RegExpNameMatch.Parser.header (intro.tokens ++ tail)) =
    (fun tail => some (d,tail))
  ready : beginScript d = some (start d)

structure Checked (d : Header) (w : Store) (b : Block) : Prop where
  source : Valid false b.source
  room : decide (b.rows.length ≤ b.source.tokens.length) = true
  exact : (fun k tail => rows d (k + b.rows.length) (b.source.tokens ++ tail)) =
    (fun k tail => lead b.rows (rows d k tail))
  effect : execute d.result b.rows w = some (extend w b.change)

inductive Chain (d : Header) : Store → List Block → Prop where
  | done : Chain d w []
  | next : Checked d w b → Chain d (extend w b.change) bs → Chain d w (b :: bs)

variable {d : Header} {w : Store} {bs : List Block}

theorem Chain.covered (ok : Chain d w bs) : Covered false (bs.map Block.source) := by
  induction ok with
  | done => exact .nil
  | next first _ ih => exact .next first.source ih

theorem Chain.room (ok : Chain d w bs) :
    (body bs).length ≤ (tokens (bs.map Block.source)).length := by
  induction ok with
  | done => exact Nat.le_refl _
  | next part _ ih =>
    rw [body,List.map_cons,tokens,List.length_append,List.length_append]
    exact Nat.add_le_add (of_decide_eq_true part.room) ih

theorem Chain.parsed (ok : Chain d w bs) (enough : (body bs).length ≤ k) :
    rows d k (tokens (bs.map Block.source)) = some (body bs) := by
  induction ok generalizing k with
  | done => cases k <;> rfl
  | @next _ b bs part _ ih =>
    rw [body,List.length_append] at enough
    have room := Nat.le_trans (Nat.le_add_right _ _) enough
    have later : (body bs).length ≤ k - b.rows.length := by
      apply Nat.le_sub_of_add_le
      rw [Nat.add_comm]
      exact enough
    let tail := tokens (bs.map Block.source)
    have eq : rows d (k - b.rows.length + b.rows.length) (b.source.tokens ++ tail) =
        lead b.rows (rows d (k-b.rows.length) tail) := congrFun (congrFun part.exact _) _
    rw [Nat.sub_add_cancel room] at eq
    rw [List.map_cons,tokens,body,eq]
    unfold tail
    rw [ih later,lead_some]

theorem Chain.executed (ok : Chain d w bs) :
    ∃ v, execute d.result (body bs) w = some v := by
  induction ok with
  | done => exact ⟨_,rfl⟩
  | next part _ ih =>
    rw [body,RegExpNameMatch.continue_after part.effect]
    exact ih

end JsProof.Test262.RegExpNameParts
