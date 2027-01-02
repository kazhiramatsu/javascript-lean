import JModelModuleRead
import Test262ModuleSourceRefusal

/-!
This caller has a separate scanner for its template substitutions.
Retain the exact scanner in the closed plan. The four dependencies use
the ordinary Module goal, in the supplied file order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceGuard
open Test262 Test262.ModuleSourceRefusal
open Test262.Runtime (Tokens)
open Flow (System Runs)
variable {W Q R : Type} {sys : System W Q R} {s : W} {g : Graph} {c : Contents}
  {strict : Bool} {text : String} {p : ModuleSourceRefusal.Program}

theorem covered {line data ts} (h : Lex.Scanned line data ts) :
    ∃ n, Lex.scan n line data = some ts := by
  induction h with
  | done => exact ⟨1,rfl⟩
  | next part _ ih =>
    obtain ⟨n,rest⟩ := ih
    refine ⟨n+1,?_⟩
    rw [Lex.scan]
    exact Objects.Assign.bind_some_iff.mpr ⟨_,part,Objects.Assign.bind_some_iff.mpr ⟨_,rest,rfl⟩⟩

def scan (n : Nat) (text : String) : JsProof.Result Tokens :=
  match Lex.scan n true (bytes text) with
  | none => reject "source-refusal" "invalid diagnostic template"
  | some ts => .ok ts

theorem scan_iff {ts} : (∃ n, scan n text = .ok ts) ↔ Lex.Scanned true (bytes text) ts := by
  constructor
  · rintro ⟨n,yes⟩
    unfold scan at yes
    cases read : Lex.scan n true (bytes text) with
    | none => rw [read] at yes; cases yes
    | some _ => rw [read] at yes; cases yes; exact Lex.scanned read
  · intro h
    obtain ⟨n,read⟩ := covered h
    exact ⟨n,by rw [scan,read]⟩

def Script (sys : System W Q R) (s : W) (strict : Bool) (text : String)
    (p : ModuleSourceRefusal.Program) :=
  Runtime.input strict text = some (bytes text) ∧
    ∃ n, Runs sys (decode (scan n) Read.parse text) s p s

theorem script_iff : Script sys s strict text p ↔ Read.Reads strict text p := by
  constructor
  · rintro ⟨input,n,yes⟩
    obtain ⟨ts,lex,parse,_⟩ := decode_iff.mp yes
    exact ⟨ts,input,scan_iff.mp ⟨n,lex⟩,parse⟩
  · rintro ⟨ts,input,lex,parse⟩
    obtain ⟨n,read⟩ := scan_iff.mpr lex
    exact ⟨input,n,decode_iff.mpr ⟨ts,read,parse,rfl⟩⟩

def Files (sys : System W Q R) (s : W) (g : Graph) (c : Contents) :=
  (∀ strict, Script sys s strict g.entry.source c.program) ∧
    ModuleRead.Read sys Read.trap g.gate s c.trap s ∧
    ModuleRead.Read sys Read.importer g.phased s c.phased s ∧
    ModuleRead.Read sys Read.importer g.ordinary s c.ordinary s ∧
    ModuleRead.Read sys Read.importer g.multiline s c.multiline s

theorem files_iff : Files sys s g c ↔ Reads g c := by
  rw [Files,ModuleRead.read_iff,ModuleRead.read_iff,ModuleRead.read_iff,ModuleRead.read_iff]
  constructor
  · rintro ⟨read,trap,a,b,d⟩
    exact ⟨fun st => script_iff.mp (read st),trap.1,a.1,b.1,d.1⟩
  · intro h
    exact ⟨fun st => script_iff.mpr (h.script st),⟨h.gate,rfl⟩,⟨h.phased,rfl⟩,
      ⟨h.ordinary,rfl⟩,⟨h.multiline,rfl⟩⟩

end JsProof.JSCert.Registered.SourceGuard
