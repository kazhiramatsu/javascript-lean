import JModelPipeline
import Test262ModuleSourceBindingRead

/-!
A Module file is scanned from its own first byte, with the goal's web
extensions disabled. The relational scanner admits any successful fuel.
The supplied order of files and their names remain available to linking.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ModuleRead
open Flow Test262
open Test262.Modules (File)
open Test262.Runtime (Tokens)
open Test262.ModuleSourceBinding.Read (Parsed)

variable {W Q R A B : Type} {sys : System W Q R} {s t : W}
  {first : Tokens → Option A} {second : Tokens → Option B}
  {f g : File} {a : A} {b : B} {files : List File}

def scan (fuel : Nat) (source : String) : JsProof.Result Tokens :=
  match Runtime.Lex.scan false fuel true (bytes source) with
  | some ts => .ok ts
  | none => reject "module-scan" "Unsupported module token or insufficient fuel"

theorem scan_iff {source : String} {ts : Tokens} :
    (∃ fuel, scan fuel source = .ok ts) ↔
      Runtime.Lex.Scanned false true (bytes source) ts := by
  constructor
  · rintro ⟨n,h⟩
    unfold scan at h
    cases eq : Runtime.Lex.scan false n true (bytes source) with
    | none => rw [eq] at h; cases h
    | some _ => rw [eq] at h; cases h; exact Runtime.Lex.scan_sound eq
  · intro h
    obtain ⟨n,eq⟩ := h.covered
    exact ⟨n, by rw [scan,eq]⟩

def Read (sys : System W Q R) (p : Tokens → Option A) (f : File)
    (s : W) (a : A) (t : W) : Prop :=
  ∃ n, Runs sys (decode (scan n) p f.source) s a t

theorem read_iff : Read sys first f s a t ↔ Parsed first f a ∧ s = t := by
  constructor
  · rintro ⟨n,run⟩
    obtain ⟨ts,lex,ast,same⟩ := decode_iff.mp run
    exact ⟨⟨ts,scan_iff.mp ⟨n,lex⟩,ast⟩,same⟩
  · rintro ⟨⟨ts,h,ast⟩,same⟩
    obtain ⟨n,lex⟩ := scan_iff.mpr h
    exact ⟨n,decode_iff.mpr ⟨ts,lex,ast,same⟩⟩

def Single (sys : System W Q R) (s : W) (p : Tokens → Option A)
    (files : List File) (obs : File → A → Prop) : Prop :=
  ∃ f n, files = [f] ∧ wp sys (decode (scan n) p f.source) (fun a t => t = s ∧ obs f a) s

theorem single_iff {obs : File → A → Prop} :
    Single sys s first files obs ↔
      ∃ f a, files = [f] ∧ Parsed first f a ∧ obs f a := by
  constructor
  · rintro ⟨f,n,order,a,t,run,_,ok⟩
    exact ⟨f,a,order,(read_iff.mp ⟨n,run⟩).1,ok⟩
  · rintro ⟨f,a,order,ast,ok⟩
    obtain ⟨n,run⟩ := (read_iff (sys := sys) (s := s) (t := s)).mpr ⟨ast,rfl⟩
    exact ⟨f,n,order,a,s,run,rfl,ok⟩

def Pair (sys : System W Q R) (s : W) (p : Tokens → Option A) (q : Tokens → Option B)
    (files : List File) (obs : File → File → A → B → Prop) : Prop :=
  ∃ f g m n, files = [f,g] ∧
    wp sys ((decode (scan m) p f.source).bind fun a =>
      (decode (scan n) q g.source).bind fun b => .done (a,b))
      (fun ab t => t = s ∧ obs f g ab.1 ab.2) s

theorem pair_iff {obs : File → File → A → B → Prop} :
    Pair sys s first second files obs ↔
      ∃ f g a b, files = [f,g] ∧ Parsed first f a ∧ Parsed second g b ∧ obs f g a b := by
  constructor
  · rintro ⟨f,g,m,n,order,run⟩
    obtain ⟨a,u,ra,rest⟩ := wp.bind_iff.mp run
    obtain ⟨b,v,rb,done⟩ := wp.bind_iff.mp rest
    exact ⟨f,g,a,b,order,(read_iff.mp ⟨m,ra⟩).1,(read_iff.mp ⟨n,rb⟩).1,
      (wp.done.mp done).2⟩
  · rintro ⟨f,g,a,b,order,p,q,ok⟩
    obtain ⟨m,ra⟩ := (read_iff (sys := sys) (s := s) (t := s)).mpr ⟨p,rfl⟩
    obtain ⟨n,rb⟩ := (read_iff (sys := sys) (s := s) (t := s)).mpr ⟨q,rfl⟩
    exact ⟨f,g,m,n,order,wp.bind_iff.mpr ⟨a,s,ra,
      wp.bind_iff.mpr ⟨b,s,rb,wp.done.mpr ⟨rfl,ok⟩⟩⟩⟩

end JsProof.JSCert.Registered.ModuleRead
