import Test262Computed
import Test262ModuleSource
import ObjectAssignPlan

/-!
Top-level await in a computed property name or an indexed assertion.
Use the existing computed-property parser only after recording the
suspension points. An await in an initializer, argument, return body
or comparison operand cannot stand for an awaited property reference.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.ModuleAwaitKeys
open Values Objects Classes.WithComputed

abbrev lexAll := Classes.WithComputed.lexAll

theorem required {b : Bool} {u : Unit} (ok : (guard b : Option Unit) = some u) : b = true := by
  cases b <;> first | rfl | contradiction

def take : List Classes.WithComputed.Kind → Tokens → Option Tokens
  | [],ts => some ts
  | _::_,[] => none
  | k::ks,t::ts => if k = t.kind then take ks ts else none

-- Read the terminal client backwards. Success skips the catch and
-- calls $DONE once. A throw would execute a distinct call with an error.
def client (ts : Tokens) : Option Tokens := do
  let body ← take [.word "try",.lc] ts
  let ⟨.word caught,_⟩::tail ←
    take [.semi,.rp,.lp,.word "$DONE",.rc,.semi,.rp] body.reverse | none
  guard (identifier caught && caught != "$DONE")
  let rest ← take [.lp,.word "$DONE",.lc,.rp,.word caught,.lp,.word "catch",.rc] tail
  return rest.reverse

-- Prior tokens are stored in reverse order. String must apply to the
-- entire awaited expression, and no trailing operation is permitted.
def position : Tokens → Tokens → Bool
  | ⟨.lb,_⟩::_,⟨.rb,_⟩::_ => true
  | ⟨.lp,_⟩::⟨.word "String",_⟩::⟨.lb,_⟩::_,⟨.rp,_⟩::⟨.rb,_⟩::_ => true
  | _,_ => false

def numeral : Tokens → Option (Nat × Tokens)
  | ⟨.natural n,_⟩::tail => some (n,tail)
  | _ => none

theorem numeral_source {ts n tail} (ok : numeral ts = some (n,tail)) :
    ∃ line, ts = ⟨.natural n,line⟩::tail := by
  cases ts with
  | nil => contradiction
  | cons t rest =>
    obtain ⟨k,line⟩ := t
    cases k <;> first | contradiction | cases ok; exact ⟨_,rfl⟩

def lower (prior : Tokens) : Nat → Tokens → Option (Tokens × List Nat)
  | _,[] => some ([],[])
  | 0,_::_ => none
  | fuel+1,t::ts =>
    if t.kind = .word "await" then do
      let (n,tail) ← numeral ts
      guard (position prior tail && decide (n ≤ limit))
      let token : Token := ⟨.natural n,t.line⟩
      let (rest,values) ← lower (token::prior) fuel tail
      return (token::rest,n::values)
    else do
      let (rest,values) ← lower (t::prior) fuel ts
      return (t::rest,values)

inductive Lowered : Tokens → Tokens → Tokens → List Nat → Prop where
  | done : Lowered prior [] [] []
  | keep {t : Token} : t.kind ≠ .word "await" → Lowered (t::prior) ts tail vs →
      Lowered prior (t::ts) (t::tail) vs
  | pause {t : Token} : t.kind = .word "await" → position prior ts = true → n ≤ limit →
      Lowered (⟨.natural n,t.line⟩::prior) ts tail vs →
      Lowered prior (t::⟨.natural n,line⟩::ts) (⟨.natural n,t.line⟩::tail) (n::vs)

theorem lowered {fuel prior ts out vs} (ok : lower prior fuel ts = some (out,vs)) :
    Lowered prior ts out vs := by
  induction fuel generalizing prior ts out vs with
  | zero =>
    cases ts with
    | nil => cases ok; exact .done
    | cons => contradiction
  | succ fuel ih =>
    cases ts with
    | nil => cases ok; exact .done
    | cons t ts =>
      rw [lower] at ok
      split at ok
      next yes =>
        obtain ⟨⟨n,tail⟩,num,ok⟩ := Assign.bind_some_iff.mp ok
        obtain ⟨_,g,ok⟩ := Assign.bind_some_iff.mp ok
        obtain ⟨pos,small⟩ := Bool.and_eq_true_iff.mp (required g)
        obtain ⟨⟨rest,values⟩,more,ok⟩ := Assign.bind_some_iff.mp ok
        cases ok
        obtain ⟨line,rfl⟩ := numeral_source num
        exact .pause yes pos (of_decide_eq_true small) (ih more)
      next no =>
        obtain ⟨⟨rest,values⟩,more,ok⟩ := Assign.bind_some_iff.mp ok
        cases ok
        exact .keep no (ih more)

theorem Lowered.length {prior ts out vs} (h : Lowered prior ts out vs) :
    ts.length = out.length + vs.length := by
  induction h with
  | done => rfl
  | keep _ _ ih => rw [List.length_cons,List.length_cons,ih,Nat.succ_add]
  | pause _ _ _ _ ih =>
    simp only [List.length_cons,ih,Nat.succ_add,Nat.add_succ]

def amount : Expression → Option Nat
  | .atom (.literal (.natural n)) => some n
  | _ => none

def indexed (a : Assertion) : Option Nat :=
  match a.before,a.actual with
  | none,.access _ key _ _ => amount key
  | _,_ => none

def project {α : Type} (f : α → Option Nat) : List α → Option (List Nat)
  | [] => some []
  | x::xs => do
    let n ← f x
    let ns ← project f xs
    return n::ns

theorem projected {α : Type} {f : α → Option Nat} {xs ns} (ok : project f xs = some ns) :
    xs.length = ns.length := by
  induction xs generalizing ns with
  | nil => cases ok; rfl
  | cons _ _ ih =>
    rw [project] at ok
    obtain ⟨_,_,ok⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,more,ok⟩ := Assign.bind_some_iff.mp ok
    cases ok
    exact congrArg Nat.succ (ih more)

def itemAmount (i : Item) : Option Nat := amount i.key

def operands (p : Classes.WithComputed.Program) : Option (List Nat) := do
  let keys ← project itemAmount p.items
  let refs ← project indexed p.statements
  return keys ++ refs

structure Program where
  code : Classes.WithComputed.Program
  values : List Nat
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let inner ← client ts
  let (tokens,vs) ← lower [] (inner.length+1) inner
  let code ← Classes.WithComputed.parse tokens
  guard (decide (code.global = .empty) && !code.items.isEmpty && !code.statements.isEmpty)
  guard (decide (operands code = some vs))
  return ⟨code,vs⟩

structure Parsed (ts : Tokens) (p : Program) : Prop where
  body : ∃ inner tokens, client ts = some inner ∧ Lowered [] inner tokens p.values ∧
    Classes.WithComputed.parse tokens = some p.code
  closed : p.code.global = .empty
  names : p.code.items.isEmpty = false
  assertions : p.code.statements.isEmpty = false
  order : operands p.code = some p.values

theorem Parsed.count {ts p} (h : Parsed ts p) :
    p.values.length = p.code.items.length + p.code.statements.length := by
  obtain ⟨keys,names,more⟩ := Assign.bind_some_iff.mp h.order
  obtain ⟨refs,tests,more⟩ := Assign.bind_some_iff.mp more
  have eq : keys ++ refs = p.values := Option.some.inj more
  rw [←eq,List.length_append,projected names,projected tests]

theorem parsed {ts p} (ok : parse ts = some p) : Parsed ts p := by
  unfold parse at ok
  obtain ⟨inner,wrapped,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨tokens,vs⟩,cut,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨code,source,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,shape,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,order,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  have valid := required shape
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at valid
  exact ⟨⟨inner,tokens,wrapped,lowered cut,source⟩,valid.1.1,valid.1.2,valid.2,
    of_decide_eq_true (required order)⟩

end JsProof.Test262.ModuleAwaitKeys
