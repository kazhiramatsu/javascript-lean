import Test262RegExpDelimiterPattern
import Test262RegExpNameCreate

/-! Delimiter-aware Script literals and runtime RegExp slots.
The actual matcher comes from the full context grammar. Its layout
holds array information only and never substitutes for the matcher. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.RegExpPatternSource
open Objects
open Values (Text)
open Objects.RegExpContext (Rule)
open RegExpTemplate (Frame)
open RegExpDelimiterScan (splitBody)
open RegExpNameCreate (create Created created)
open StringScripts (World)

structure Source where
  pattern : Text
  flags : Text
  deriving Lean.ToExpr

def Source.input (s : Source) : RegExpNameCreate.Source := ⟨true,⟨s.pattern,some s.flags⟩⟩

def escapes : List Char → Bool
  | [] => true
  | '\\' :: c :: rest => (bytes "xwWdDsS/|.*+?()[]^$-tnrfv\\").contains c && escapes rest
  | '\\' :: [] => false
  | _ :: cs => escapes cs

def compile (s f : Text) : Option Rule := do
  let cs := s.map Char.ofNat
  let fs := f.map Char.ofNat
  guard (s.all (fun u => 32 ≤ u && u < 127) && f.all (fun u => u < 128))
  guard (escapes cs && RegExpContext.Syntax.flags (bytes "giysm") fs)
  let (q,n,[]) ← RegExpDelimiter.expression cs.length (.basic .empty) 0 cs | none
  let p ← RegExpContext.build q n fs
  return p.rule

def literal (name : String) : Option Source := do
  let '/' :: xs := bytes name | none
  let (cs,fs) ← splitBody xs
  let s : Source := ⟨cs.map Char.toNat,fs.map Char.toNat⟩
  guard (compile s.pattern s.flags).isSome
  return s

theorem split_literal (ok : literal name = some s) :
    ∃ cs fs, bytes name = '/' :: cs ++ '/' :: fs ∧
      s.pattern = cs.map Char.toNat ∧ s.flags = fs.map Char.toNat := by
  unfold literal at ok
  split at ok
  next head =>
    obtain ⟨⟨cs,fs⟩,split,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,_,last⟩ := Assign.bind_some_iff.mp rest
    cases last
    exact ⟨cs,fs,by rw [head,RegExpDelimiterScan.exact_split split];rfl,rfl,rfl⟩
  next => cases ok

def config (p : Rule) : RegExpNames.Program :=
  ⟨.empty,List.replicate p.count none,p.global,false⟩

def layout (s f : Text) := (compile s f).map config

def enter (s : Source) (h : World) : Option (Frame × Rule × World) := do
  let p ← compile s.pattern s.flags
  let (x,u) ← create layout s.input h
  return (x,p,u)

structure Entered (s : Source) (h : World) (x : Frame) (p : Rule) (u : World) : Prop where
  parsed : compile s.pattern s.flags = some p
  made : Created layout s.input h x u
  info : x.source = s.pattern ∧ x.flags = s.flags ∧ x.pattern = config p
  count : p.body.upper ≤ p.count ∧ p.count = p.body.slots.length

theorem numbered (ok : compile s f = some p) :
    p.body.upper ≤ p.count ∧ p.count = p.body.slots.length := by
  obtain ⟨_,_,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp more
  obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next =>
    obtain ⟨q,valid,last⟩ := Assign.bind_some_iff.mp done
    cases last
    exact ⟨(RegExpContext.numbered valid).1,(RegExpContext.numbered valid).2.1⟩
  next => cases done

theorem entered (ok : enter s h = some (x,p,u)) : Entered s h x p u := by
  obtain ⟨code,parsed,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨rx,t⟩,made,last⟩ := Assign.bind_some_iff.mp more
  cases last
  have actual := created made
  have valid : layout s.pattern s.flags = some x.pattern := actual.code
  rw [layout,parsed] at valid
  exact ⟨parsed,actual,⟨actual.inputs.1,actual.inputs.2,(Option.some.inj valid).symm⟩,
    numbered parsed⟩

end JsProof.Test262.RegExpPatternSource
