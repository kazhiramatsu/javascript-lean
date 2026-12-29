import Test262ModuleSourceBinding
import Test262ModuleSourceRealmRead

/-!
A strict Module importer and a closed, acyclic set of source re-exports.
Every relative request has a distinct supplied file. The reserved host
specifier is never interpreted as a filename. No assertion can introduce
a second local binding or choose a different namespace key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ModuleSourceBinding
open Values
open JsProof.Test262.Runtime (Tokens Lexeme)
open ModuleAsync.Read (take)
open Modules (File)
open ModuleSourceRealm.Read (ending same intrinsic)

structure Importer where
  access : Access
  owner : String
  field : String
  expected : Text
  deriving Repr

structure Forwarder where
  alias : String
  specifier : String
  deriving Repr

structure Bridge where
  left : String
  right : String
  deriving Repr

inductive Graph where
  | single (name : String) (f : Forwarder)
  | double (name : String) (bridge : Bridge) (first : String) (a : Forwarder)
      (second : String) (b : Forwarder)
  deriving Repr

structure Program where
  importer : Importer
  graph : Graph
  deriving Repr

namespace Read

def fromFile : Tokens → Option (String × Tokens) := fun ts => do
  let ⟨.str s,_⟩ :: ⟨.semi,_⟩ :: tail ← take [.word "from"] ts | none
  let name ← Modules.Parse.ascii s
  guard (Modules.fileFormat name == some .javascript)
  return (name,tail)

def request : Tokens → Option (Access × Tokens)
  | ⟨.lc,_⟩ :: ⟨.word x,_⟩ :: ⟨.rc,_⟩ :: ts => do
    guard (Realm.available x)
    return (.named x,ts)
  | ⟨.star,_⟩ :: ⟨.word "as",_⟩ :: ⟨.word x,_⟩ :: ts => do
    guard (Realm.available x)
    return (.space x,ts)
  | _ => none

def field (a : Access) (ts : Tokens) : Option (String × List Lexeme × Tokens) := do
  match a with
  | .named x =>
    let t ← take [.word x] ts
    return (x,[.word x],t)
  | .space x =>
    let ⟨.word k,_⟩ :: t ← take [.word x,.dot] ts | none
    guard (Realm.available k)
    return (k,[.word x,.dot,.word k],t)

def importer (ts : Tokens) : Option Importer := do
  let (a,t) ← request (← take [.word "import"] ts)
  let (owner,t) ← fromFile t
  let (k,expr,t) ← field a (← take (same ++ [.word "typeof"]) t)
  let ⟨.comma,_⟩ :: ⟨.str ty,_⟩ :: t := t | none
  let t ← ending t
  let t ← take ([.word "assert",.lp] ++ expr ++ [.word "instanceof"] ++ intrinsic) t
  let [] ← ending t | none
  return ⟨a,owner,k,ty⟩

def forwarder (ts : Tokens) : Option Forwarder := do
  let ⟨.word x,_⟩ :: ⟨.word "from",_⟩ :: ⟨.str spec,_⟩ :: t ←
    take [.word "import",.word "source"] ts | none
  guard (Realm.available x)
  let [] ← take [.semi,.word "export",.lc,.word x,.rc,.semi] t | none
  return ⟨x,← Modules.Parse.ascii spec⟩

def star (ts : Tokens) := do fromFile (← take [.word "export",.star] ts)

def bridge (ts : Tokens) : Option Bridge := do
  let (a,t) ← star ts
  let (b,[]) ← star t | none
  return ⟨a,b⟩

def parse (read : Tokens → Option α) (f : File) : Option α := do
  read (← Modules.tokenizeModule f.source)

def Parsed (read : Tokens → Option α) (f : File) (v : α) : Prop :=
  ∃ ts, Runtime.Lex.Scanned false true (bytes f.source) ts ∧ read ts = some v

theorem parsed {read : Tokens → Option α} {f v} (h : parse read f = some v) : Parsed read f v := by
  obtain ⟨ts,scanned,step⟩ := Objects.Assign.bind_some_iff.mp h
  exact ⟨ts,Modules.tokenized scanned,step⟩

def decode : List File → Option Program
  | [root,dep] => do
    let i ← parse importer root
    let f ← parse forwarder dep
    return ⟨i,.single dep.name f⟩
  | [root,first,second,hub] => do
    let i ← parse importer root
    let a ← parse forwarder first
    let b ← parse forwarder second
    let g ← parse bridge hub
    return ⟨i,.double hub.name g first.name a second.name b⟩
  | _ => none

inductive Reads : List File → Program → Prop where
  | single {root dep i f} : Parsed importer root i → Parsed forwarder dep f →
    Reads [root,dep] ⟨i,.single dep.name f⟩
  | double {root first second hub i a b g} : Parsed importer root i →
    Parsed forwarder first a → Parsed forwarder second b → Parsed bridge hub g →
    Reads [root,first,second,hub] ⟨i,.double hub.name g first.name a second.name b⟩

theorem decoded {files p} (h : decode files = some p) : Reads files p := by
  unfold decode at h
  split at h
  · obtain ⟨i,pi,rest⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨f,pf,last⟩ := Objects.Assign.bind_some_iff.mp rest
    cases last
    exact .single (parsed pi) (parsed pf)
  · obtain ⟨i,pi,rest⟩ := Objects.Assign.bind_some_iff.mp h
    obtain ⟨a,pa,rest⟩ := Objects.Assign.bind_some_iff.mp rest
    obtain ⟨b,pb,rest⟩ := Objects.Assign.bind_some_iff.mp rest
    obtain ⟨g,pg,last⟩ := Objects.Assign.bind_some_iff.mp rest
    cases last
    exact .double (parsed pi) (parsed pa) (parsed pb) (parsed pg)
  · contradiction

end Read
end JsProof.Test262.ModuleSourceBinding
