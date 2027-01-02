import JModelPipeline
import Test262ModulePayload

/-!
The import payload grammar admits hexadecimal octets. Read the actual
entry before selecting its typed payload, even when a text request uses
the entry's own URL. Source lists with unused auxiliaries fail to load.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.PayloadRead
open Test262 Test262.ModulePayload
open Flow (Plan Runs System)
open Modules (File)

variable {W Q R : Type} {sys : System W Q R} {s t : W}
  {k : ModulePayload.Kind} {f : File} {e : Entry} {fs : List File} {v : ModulePayload.Input}

def lexer (n : Nat) (text : String) : JsProof.Result Runtime.Tokens :=
  match Read.scan n true (bytes text) with
  | some ts => .ok ts
  | none => reject "module-data" "Unsupported payload syntax or insufficient fuel"

theorem covered {line cs ts} (ok : Read.Scanned line cs ts) :
    ∃ n, Read.scan n line cs = some ts := by
  induction ok with
  | done => exact ⟨0,rfl⟩
  | next piece _ ih =>
    obtain ⟨n,rest⟩ := ih
    exact ⟨n+1,by simp only [Read.scan,piece,Option.bind_eq_bind,
      Option.bind_some,rest]; rfl⟩

theorem importer_iff :
    (∃ n, Runs sys (decode (lexer n) (Read.importer k) f.source) s e t) ↔
    Read.Parsed k f.source e ∧ s = t := by
  constructor
  · rintro ⟨n,run⟩
    obtain ⟨ts,lex,parsed,eq⟩ := decode_iff.mp run
    unfold lexer at lex
    cases h : Read.scan n true (bytes f.source) with
    | none => rw [h] at lex; cases lex
    | some tokens =>
      rw [h] at lex
      cases lex
      exact ⟨⟨_,Read.scanned h,parsed⟩,eq⟩
  · rintro ⟨⟨ts,scan,parsed⟩,rfl⟩
    obtain ⟨n,lex⟩ := covered scan
    exact ⟨n,decode_iff.mpr ⟨ts,by rw [lexer,lex],parsed,rfl⟩⟩

theorem load_iff : Read.load k f e fs = some v ↔ Read.Loads f e k fs v := by
  refine ⟨Read.loaded,?_⟩
  intro h
  cases h with
  | self name => simp [Read.load,name]
  | other name different supplied =>
    rw [Read.load,ite_eq_left ⟨name,different⟩]
    cases supplied with
    | text => rfl
    | bytes encoded => rw [Read.data,encoded.read_eq]; rfl

def fetch (k : ModulePayload.Kind) (f : File) (fs : List File) (e : Entry) :
    Plan W Q R ModulePayload.Program :=
  match Read.load k f e fs with
  | some a => .done ⟨f.name,e,a⟩
  | none => .blocked "missing or mismatched module payload"

def Decoded (sys : System W Q R) (s : W) (k : ModulePayload.Kind) (files : List File)
    (p : ModulePayload.Program) (t : W) :=
  ∃ root fs n, files = root :: fs ∧
    Runs sys ((decode (lexer n) (Read.importer k) root.source).bind (fetch k root fs)) s p t

theorem decoded_iff {files p} : Decoded sys s k files p t ↔ Read.Reads k files p ∧ s = t := by
  constructor
  · rintro ⟨root,fs,n,rfl,run⟩
    obtain ⟨a,u,source,data⟩ := Runs.bind_iff.mp run
    obtain ⟨parsed,rfl⟩ := (importer_iff (f:=root)).mp ⟨n,source⟩
    unfold fetch at data
    cases h : Read.load k root a fs with
    | none => rw [h] at data; cases data
    | some v =>
      rw [h] at data
      cases data
      exact ⟨.root parsed (load_iff.mp h),rfl⟩
  · rintro ⟨h,rfl⟩
    cases h with
    | @root e f rest v parsed data =>
      obtain ⟨n,source⟩ := (importer_iff (sys:=sys) (s:=s) (f:=f)).mpr ⟨parsed,rfl⟩
      exact ⟨f,rest,n,rfl,Runs.bind_iff.mpr ⟨e,s,source,
        by rw [fetch,load_iff.mpr data]; exact .done⟩⟩

end JsProof.JSCert.Registered.PayloadRead
