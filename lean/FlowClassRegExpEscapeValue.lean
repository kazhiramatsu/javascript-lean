import FlowClassRegExpEscapeCall
import FlowClassRegExpAccess
import FlowLinearIsolate
import Test262RegExpEscape

/-! Read the methods in the fixed realm without changing the lexical
    bindings. Each numeric operand passes through ToUint16 independently. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpEscape.EscapeFlow
open Objects
open Values (Text Number)
open Flow (Runs)
open Flow.Linear (Code effect sequence machine expectTrue Confirms isolate fetch insist)
open RegExpMatch.AccessFlow (path path_effect resolves)

def methodReads (refs : List RegExpMatch.Lookup) : Code W Unit :=
  (isolate initial (path refs)).bind fun _ => .done ()

theorem method_iff {refs} {w t : W} : Runs machine (methodReads refs) w () t ↔
    RegExpMatch.Resolved initial refs ∧ t = w := by
  rw [methodReads,Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,_,hit,done⟩
    obtain ⟨read,rfl⟩ := Flow.Linear.isolate_iff.mp hit
    cases done
    exact ⟨resolves.mp ((path_effect ..).run.mp read).1,rfl⟩
  rintro ⟨ok,rfl⟩
  exact ⟨_,_,Flow.Linear.isolate_iff.mpr
    ⟨(path_effect ..).run.mpr ⟨resolves.mpr ok,rfl⟩,rfl⟩,.done⟩

def codes : List Nat → Code W Text
  | [] => .done []
  | u :: us => fetch (Strings.Series.fromCode (Number.ofNat u)) fun head =>
    (codes us).bind fun rest => .done (head ++ rest)

theorem encoded {s} (ok : Units s s) (w : W) : effect (codes s) w = some (s,w) := by
  induction s with
  | nil => rfl
  | cons u us ih =>
    cases ok with | cons first rest =>
    rw [codes,first.2.2.2,fetch,sequence,ih rest]
    rfl

def literal (s : Text) : Code W Text :=
  insist (Strings.allowed s) (.done s)

def term : Term → Code Env Text
  | .literal s => literal s
  | .codes s => (methodReads fromRefs).bind fun _ =>
    (expectTrue (Strings.allowed s)).bind fun _ => codes s
  | .ref n => .read fun e => fetch (lookup n e) .done

theorem given_iff {e x s} : Given e x s ↔ value e x = some s := by
  refine ⟨?_,given⟩
  intro ok
  cases ok with
  | ref read => exact read
  | literal valid | codes _ valid =>
    rw [value,ite_eq_left (Strings.allowed_iff.mpr valid)]

theorem term_effect (x e) : effect (term x) e = (value e x).map (fun s => (s,e)) := by
  cases x with
  | literal a =>
    rw [term,literal,insist,value]
    cases Strings.allowed a <;> rfl
  | codes a =>
    rw [term,sequence,Flow.Linear.runs_iff.mp (method_iff.mpr ⟨installed.fromCodes,rfl⟩)]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,Confirms.test,value]
    cases hit : Strings.allowed a
    · rfl
    rw [ite_eq_left rfl,Option.bind_eq_bind,Option.bind_some,encoded (units (Strings.allowed_iff.mp hit).1)]
    rfl
  | ref n =>
    rw [term,effect,value]
    cases lookup n e <;> rfl

theorem term_iff {e x s t} : Runs machine (term x) e s t ↔ Given e x s ∧ t = e := by
  rw [given_iff,Flow.Linear.runs_iff,term_effect]
  cases value e x
  · exact ⟨fun no => (by cases no),fun no => (by cases no.1)⟩
  exact ⟨fun h => (by cases h; exact ⟨rfl,rfl⟩),fun ⟨h,rfl⟩ => (by cases h; rfl)⟩

end JsProof.Test262.RegExpEscape.EscapeFlow
