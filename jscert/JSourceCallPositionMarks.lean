import JSourceCallPositionPath

/-!
Mark the opening parenthesis, the anonymous function, the argument
list and the final closing parenthesis of an immediate invocation.
Every token mark exists under CallReader.read alone.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.CallPosition
open Typed CallTree CallReader
open Pipe (Package)

variable {source : String} {q child other : Code} {p : Package} {args : List Code}
  {i j a b : Nat} {k l : Token} {path alt : List Nat}

open CallOrder (atPath)

structure Site where
  opening : Nat
  keyword : Nat
  arguments : Nat
  closing : Nat
  deriving Repr, DecidableEq

def Site.stop (s : Site) := s.closing + 1
def Site.Ordered (s : Site) :=
  s.opening < s.keyword ∧ s.keyword < s.arguments ∧ s.arguments < s.closing

def marks (q : Code) (path : List Nat) (p : Package) (args : List Code) : Site :=
  let n := start q path
  ⟨n,n + 1,n + ((head p.cmds).length - 1),n + ((written (.call p args)).length - 1)⟩

structure Marked (q : Code) (s : Site) : Prop where
  order : s.Ordered
  opening : (written q)[s.opening]? = some .lp
  keyword : (written q)[s.keyword]? = some .function
  arguments : (written q)[s.arguments]? = some .lp
  closing : (written q)[s.closing]? = some .rp

theorem end_body (cmds : List Param.Command) : ∃ init, body cmds = init ++ [.lp] := by
  induction cmds with
  | nil => exact ⟨[.ret,.x,.semi,.rc,.rp],rfl⟩
  | cons c cs ih =>
    obtain ⟨init,tail⟩ := ih
    exact ⟨operation c ++ init,by rw [body,tail,List.append_assoc]⟩

theorem end_args (xs : List Surface) : ∃ init, emitArgs xs = init ++ [.rp] := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons e xs ih =>
    obtain ⟨init,tail⟩ := ih
    exact ⟨emit e ++ sep xs ++ init,by rw [emitArgs,tail]; simp only [List.append_assoc]⟩

private theorem stop_token (init : Tokens) (k : Token) :
    (init ++ [k])[(init ++ [k]).length - 1]? = some k := by
  rw [List.length_append,List.length_singleton,Nat.add_sub_cancel,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl

theorem marks_exact (found : atPath q path = some (.call p args)) :
    Marked q (marks q path p args) := by
  have size : 8 ≤ (head p.cmds).length := by
    rw [head,List.length_append]
    exact Nat.le_add_right 8 _
  have enough := args_length (surfaceArgs args)
  have output : written (.call p args) = head p.cmds ++ emitArgs (surfaceArgs args) := by
    rw [written,surface,emit]
  constructor
  · simp only [Site.Ordered,marks,output,List.length_append]
    omega
  · exact segment_token (i := 0) found (by rfl)
  · exact segment_token (i := 1) found (by rfl)
  · apply segment_token found
    rw [output,List.getElem?_append_left (by omega)]
    obtain ⟨init,tail⟩ := end_body p.cmds
    rw [head,tail,← List.append_assoc]
    exact stop_token _ _
  · apply segment_token found
    obtain ⟨init,tail⟩ := end_args (surfaceArgs args)
    rw [output,tail,← List.append_assoc]
    exact stop_token _ _

structure RawMark (ts : Raw) (i : Nat) (k : Token) : Prop where
  found : ∃ t, ts[i]? = some t ∧ classify t.kind = some k

/-- A witness from the very stream that was used for parsing, before
checking the byte coordinates independently. -/
theorem raw_marks (accepted : CallReader.read source = some q)
    (found : atPath q path = some (.call p args)) :
    let m := marks q path p args
    ∃ ts, Flow.Reader.lex source = .ok ts ∧ RawMark ts m.opening .lp ∧
      RawMark ts m.keyword .function ∧ RawMark ts m.arguments .lp ∧ RawMark ts m.closing .rp := by
  obtain ⟨ts,lexed,proj⟩ := Parsed.stream (read_iff.mp accepted)
  have h := marks_exact found
  exact ⟨ts,lexed,⟨projected_get proj h.opening⟩,⟨projected_get proj h.keyword⟩,
    ⟨projected_get proj h.arguments⟩,⟨projected_get proj h.closing⟩⟩

end JsProof.JSCert.Source.CallPosition

#print axioms JsProof.JSCert.Source.CallPosition.end_body
#print axioms JsProof.JSCert.Source.CallPosition.end_args
#print axioms JsProof.JSCert.Source.CallPosition.marks_exact
#print axioms JsProof.JSCert.Source.CallPosition.raw_marks
