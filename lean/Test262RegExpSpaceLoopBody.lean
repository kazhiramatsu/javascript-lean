import Test262RegExpSpaceLoopRegisters

/-! Evaluate guards in source order. A continue suppresses the
remaining tests and effects of the body. A visited position executes
the calls and assignments in order, with the diagnostic last. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpSpaceLoop
open Objects
open Values (Number Text)
open RegExpSpaceTable (present Answered answered strict)
open RegExpSpace (initial Invoked)
open RegExpSweep (num text Read Written)
open TopLevel (Env globalWrite)

def test (a b : Nat) := (Number.ofNat a).strictEqual (.ofNat b)
def lookup (p : Loop) (u : Nat) := present u p.entries
def label (p : Loop) (u : Nat) := if lookup p u then p.yes else p.no

structure Built (x : Names) (p : Loop) (u : Nat) (e h : Env) : Prop where
  global : RegExpMatch.Resolved initial RegExpSpace.charPath
  arg : Read e (x.key .cursor) (num u)
  convert : Strings.Series.Singleton u
  stored : Written e (x.key .subject) (text [u]) h
  read : Read h (x.key .subject) (text [u])

structure Changed (x : Names) (p : Loop) (u : Nat) (h t : Env) : Prop where
  call : Invoked ⟨[u],true,p.replacement⟩ initial (actual p u) (finalHeap true u)
  untouched : ∀ j o, initial.node j = some o → (finalHeap true u).node j = some o
  stored : Written h (x.key .result) (text (actual p u)) t

structure Compared (x : Names) (p : Loop) (u : Nat) (t : Env) : Prop where
  table : Read t (x.key .table) (.object 3)
  argument : Read t (x.key .cursor) (num u)
  index : Answered p.entries u (lookup p u)
  result : Read t (x.key .result) (text (actual p u))
  expected : lookup p u = true → Read t (x.key .subject) (text [u])
  diagnostic : Message (label p u) u (finalHeap true u)

def Operated (x : Names) (p : Loop) (u : Nat) (e t : Env) :=
  ∃ h, Built x p u e h ∧ Changed x p u h t ∧ Compared x p u t

theorem operated (live : At x u e) (ok : Allowed p) (small : u < 65536) :
    ∃ t, Operated x p u e t ∧ At x u t := by
  obtain ⟨store,subject,a⟩ := live.assign .subject (by decide) (by decide) (text [u])
  obtain ⟨write,result,b⟩ := a.assign .result (by decide) (by decide) (text (actual p u))
  have safe : safeText (label p u) = true := by
    rw [label];split
    · exact ok.yes
    · exact ok.no
  exact ⟨_,⟨_,⟨RegExpSpace.installed.2.1,live.cursor.read,Strings.Series.single small,store,
      subject.read⟩,⟨called true small ok.simple ok.replacement,
      fun _ _ same => frame_preserved true u same,write⟩,
    ⟨b.table.read,b.cursor.read,answered ok.dense small,result.read,
      fun _ => (subject.keep (a.cells.ne (show Role.subject ≠ .result by decide)) _).read,
      message safe small _⟩⟩,b⟩

inductive Body (x : Names) (p : Loop) (u : Nat) (e : Env) : Env → Bool → Prop where
  | first : Read e (x.key .cursor) (num u) → test u p.firstSkip = true → Body x p u e e true
  | second : Read e (x.key .cursor) (num u) → test u p.firstSkip = false →
      Read e (x.key .cursor) (num u) → test u p.skip = true → Body x p u e e true
  | check : Read e (x.key .cursor) (num u) → test u p.firstSkip = false →
      Read e (x.key .cursor) (num u) → test u p.skip = false →
      Operated x p u e t → Body x p u e t (Text.equal (actual p u) (want p u))

theorem body (live : At x u e) (ok : Allowed p) (inside : u < p.stop) :
    ∃ t, Body x p u e t (passes p u) ∧ At x u t := by
  have small := Nat.lt_of_lt_of_le inside ok.bounds.1
  have a := strict small ok.bounds.2.2.1
  have b := strict small ok.bounds.2.2.2.2
  rw [passes]
  by_cases left : u = p.firstSkip
  · rw [ite_eq_right (fun h => h.2.1 left)]
    exact ⟨_,.first live.cursor.read (a.mpr left),live⟩
  have ne : test u p.firstSkip = false := Bool.eq_false_iff.mpr (fun h => left (a.mp h))
  by_cases right : u = p.skip
  · rw [ite_eq_right (fun h => h.2.2 right)]
    exact ⟨_,.second live.cursor.read ne live.cursor.read (b.mpr right),live⟩
  rw [ite_eq_left ⟨inside,left,right⟩]
  obtain ⟨t,done,more⟩ := operated live ok small
  exact ⟨t,.check live.cursor.read ne live.cursor.read
    (Bool.eq_false_iff.mpr (fun h => right (b.mp h))) done,more⟩

end JsProof.Test262.RegExpSpaceLoop
