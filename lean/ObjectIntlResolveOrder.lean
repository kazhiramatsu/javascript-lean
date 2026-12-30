import ObjectIntlPrototype
import ObjectIntlCanonicalTrace
import ObjectIntlOptionGate

/-!
ECMA-402 §9.2.8. A service requiring an options argument still has to
canonicalize the locale list first. Preserve all effects of the list
length getter and numeric conversion, including on a rejected option.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Resolve
open Canonical (Tags collectInput)
open ConstructorRealm (Default)
open Allocate (Lookup)
variable {S A : Type}

abbrev Continue (S A : Type) :=
  ObjectId → Tags → Value → Heap S → Option (Outcome S A)

def finish (s : Service) (i : ObjectId) (options : Value) (next : Continue S A)
    (tags : Tags) (h : Heap S) :=
  if (Options.Site.mk s false).required && decide (options = Value.undef) then
    some (.typeError,h)
  else next i tags options h

def start (s : Service) (o : Canonical.Ops S) (locales options : Value)
    (next : Continue S A) (i : ObjectId) (h : Heap S) :=
  Outcome.after (collectInput o h locales) (finish s i options next)

def construct (s : Service) (props : ConstructorRealm.Ops S) (fallback : Default)
    (ctor : ObjectId) (o : Canonical.Ops S) (locales options : Value) (h : Heap S)
    (next : Continue S A) :=
  Allocate.begin s ctor (some ctor) [locales,options] h (Allocate.ordinary props) props fallback
    (fun i _ t => start s o locales options next i t)

variable {s : Service} {o : Canonical.Ops S} {h t u : Heap S}
  {props : ConstructorRealm.Ops S} {fallback : Default} {ctor i : ObjectId}
  {locales : Value}

theorem allocated (got : instanceAt props fallback ctor h = some (.normal i,t))
    (s : Service) (o : Canonical.Ops S) (locales options : Value) (next : Continue S A) :
    construct s props fallback ctor o locales options h next =
      start s o locales options next i t := by
  rw [construct,Allocate.begin,invoked,Allocate.ordinary_agrees,got]
  rfl

theorem rejected (got : instanceAt props fallback ctor h = some (.normal i,t))
    (err : collectInput o t locales = some (.typeError,u))
    (s : Service) (options : Value) (next : Continue S A) :
    construct s props fallback ctor o locales options h next = some (.typeError,u) := by
  rw [allocated got,start,err]; rfl

theorem raised {e} (got : instanceAt props fallback ctor h = some (.normal i,t))
    (err : collectInput o t locales = some (.throwValue e,u))
    (s : Service) (options : Value) (next : Continue S A) :
    construct s props fallback ctor o locales options h next = some (.throwValue e,u) := by
  rw [allocated got,start,err]; rfl

theorem missing {tags} (got : instanceAt props fallback ctor h = some (.normal i,t))
    (read : collectInput o t locales = some (.normal tags,u)) (next : Continue S A) :
    construct .display props fallback ctor o locales .undef h next = some (.typeError,u) := by
  rw [allocated got,start,read]; rfl

theorem present {tags} (got : instanceAt props fallback ctor h = some (.normal i,t))
    (read : collectInput o t locales = some (.normal tags,u))
    (option : ObjectId) (next : Continue S A) :
    construct .display props fallback ctor o locales (.object option) h next =
      next i tags (.object option) u := by
  rw [allocated got,start,read]; rfl


end JsProof.Objects.Intl.Resolve
