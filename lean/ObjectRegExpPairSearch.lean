import ObjectRegExpPairPosition

/-! The matcher consumes one complete supplementary character. Both
editions store the same end and the same numbered capture. The full
match begins at the requested index in ES2025 and at the lead surrogate
after tc39/ecma262#4111. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpPair
open Values (Text Number)
open Strings.Iteration (split)
open RegExpCore (Class Pattern Code Hit Cursor initial)
open RegExpUnicode (Edition)

structure Form where
  group : Bool
  global : Bool
  sticky : Bool
  deriving Lean.ToExpr, DecidableEq

def dot : Class := ⟨[.atom (.dot false)],false⟩

def Form.code (f : Form) : Code :=
  ⟨if f.group then .group 1 (.one dot) else .one dot,if f.group then 1 else 0,
    f.global,f.sticky,false⟩

def Position.cells (x : Position) (group : Bool) :=
  if group then [(1,[x.lead,x.trail])] else []

def Position.hit (x : Position) (s : Text) (book : Edition) (group : Bool) : Hit :=
  ⟨initial (x.beginning book) (s.drop (x.beginning book)),
    ⟨x.finish,s.drop x.finish,x.cells group⟩⟩

def Position.raw (x : Position) (tail : List Nat) (group : Bool) : Cursor :=
  ⟨x.index+1,tail,if group then [(1,[x.cp])] else []⟩

variable {x : Position} {i : Nat} {s : Text} {f : Form} {n : Number}

theorem accepts (pair : Text.SurrogatePair x.lead x.trail) : dot.accepts false x.cp = true := by
  have high : 65536 ≤ x.cp := (Text.pairPoint_range pair).1
  have valid : x.cp ≠ 10 ∧ x.cp ≠ 13 ∧ x.cp ≠ 8232 ∧ x.cp ≠ 8233 :=
    ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) high),
     Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) high),
     Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) high),
     Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) high)⟩
  have hit : (RegExpUnit.Atom.dot false).accept x.cp = true := by
    dsimp only [RegExpUnit.Atom.accept]
    rw [decide_eq_true valid];rfl
  dsimp only [dot,Class.accepts,List.any,RegExpCore.Member.accepts]
  rw [hit];rfl

theorem attempt (pair : Text.SurrogatePair x.lead x.trail) (f : Form) (tail : List Nat) :
    f.code.attempt x.index (x.cp :: tail) = some (x.raw tail f.group) := by
  have yes := accepts (x := x) pair
  cases f with
  | mk group g y =>
    cases group <;>
      simp only [Form.code,ite_true,Bool.false_eq_true,ite_false,Code.attempt,RegExpCore.compile,
        RegExpCore.character,RegExpCore.capture,initial,Cursor.advance,Cursor.store,Cursor.substring]
    · rw [ite_eq_left yes];rfl
    · rw [ite_eq_left yes,Nat.add_sub_cancel_left];rfl

theorem Interior.selected (p : Interior s i x) (index : f.code.start n = i)
    (book : Edition) :
    RegExpUnicode.search book f.code s n = some (x.hit s book f.group) := by
  obtain ⟨tail,found⟩ := p.input
  have small := Nat.le_trans (Nat.le_of_lt p.bounds.1) p.bounds.2
  dsimp only [RegExpUnicode.search]
  rw [index,ite_eq_left small,p.cursor,found,RegExpCore.scan.eq_def,attempt p.pair]
  dsimp only [Option.map,RegExpUnicode.result,initial,RegExpUnicode.restore,Position.raw]
  rw [p.beginning,p.limit]
  cases f.group with
  | false => rfl
  | true =>
    have same : Text.encode x.cp = [x.lead,x.trail] := Strings.Unicode.encode_pair p.pair
    simp only [RegExpUnicode.captures,ite_true,List.map,RegExpUnicode.units]
    rw [same,List.append_nil];rfl

theorem Interior.difference (p : Interior s i x) (group : Bool) :
    let old := x.hit s .ecma2025 group
    let fresh := x.hit s .pairStart group
    old.start.index = fresh.start.index + 1 ∧ old.stop = fresh.stop ∧
    old.full = .primitive (.text [x.trail]) ∧ fresh.full = .primitive (.text [x.lead,x.trail]) := by
  obtain ⟨rest,lead,low⟩ := p.units
  rw [p.requested] at low
  refine ⟨rfl,rfl,?_,?_⟩
  · change Value.primitive (.text ((s.drop (x.base+1)).take
      (x.base+1+1-(x.base+1)))) = _
    rw [low,Nat.add_sub_cancel_left];rfl
  · change Value.primitive (.text ((s.drop x.base).take (x.base+2-x.base))) = _
    rw [lead,Nat.add_sub_cancel_left];rfl

theorem numbered (x : Position) (s : Text) (book : Edition) :
    (x.hit s book true).stop.slot 1 = some [x.lead,x.trail] := rfl

end JsProof.Objects.RegExpPair
