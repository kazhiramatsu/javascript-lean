import Test262LiteralMethodObserve

/-!
The class binding is exposed only after successful static initialization. A literal key named await is not an IdentifierReference. Ordinary method parameters and bodies reset the Await parameter. The discarded arrow never reads the unbound outer name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LiteralMethod
open Values (Text Datum Number)
open Objects (Key ObjectId Heap Descriptor Object)
open GeneratorMeta (num str key ascii fn)
open GeneratorMeta (unpack repack)

def prior : StaticBody → Store
  | .reference _ n .. =>
    save (save (save initial "await" (num n)) "fromParam" .undef) "fromBody" .undef
  | _ => initial

def reference (h : Store) (home : ObjectId) (k : Kind) : Option Store := do
  let (id,t) ← once h home k k.key true 0 .reference
  if k == .setter then setter t home
  else do
    let (_,u) ← call t id (.explicit home) [] (k == .generator)
    pure u

def initializer (h : Store) (b : StaticBody) : Option Store := do
  match b with
  | .arrow => pure (h.allocate StaticArrow.arrowObject).2
  | _ =>
    let (home,h) := h.allocate fresh
    match b with
    | .literal n => data h home (key "await") (num n)
    | .binding k => do pure (← once h home k k.key true 1 .empty).2
    | .reference k .. => reference h home k
    | .arrow => none

def events : StaticBody → List Phase
  | .reference .generator .. => [.parameter,.suspend,.body]
  | .reference .. => [.parameter,.body]
  | _ => []

def classResult (b : StaticBody) (h : Store) : Option Result := do
  guard (h.extra.events = events b)
  match b with
  | .reference _ _ x y =>
    let param ← read h "fromParam"
    let body ← read h "fromBody"
    pure (result h [.same param (num x),.same body (num y)])
  | _ => pure ⟨h,none,[]⟩

def block (b : StaticBody) : Option Result := do
  let s := StaticArrow.prepare (prior b)
  let t ← initializer s.heap b
  classResult b (save t "C" (.object s.classInfo.ctor))

theorem exposed {b r} (ok : block b = some r) :
    ∃ t, initializer (StaticArrow.prepare (prior b)).heap b = some t ∧
      r.heap = save t "C" (.object (StaticArrow.attach (prior b)).ctor) ∧
      read r.heap "C" = some (.object (StaticArrow.attach (prior b)).ctor) ∧
      r.heap.extra.events = events b := by
  obtain ⟨t,built,ok⟩ := unpack ok
  obtain ⟨_,eq,finish⟩ := unpack ok
  have kept : r.heap = save t "C" (.object (StaticArrow.attach (prior b)).ctor) := by
    cases b with
    | reference =>
      obtain ⟨_,_,finish⟩ := unpack finish
      obtain ⟨_,_,finish⟩ := unpack finish
      cases finish
      rfl
    | _ => cases finish; rfl
  refine ⟨t,built,kept,by rw [kept,saved],?_⟩
  rw [kept]
  by_cases same : t.extra.events = events b
  · exact same
  · change guard (t.extra.events = events b) = some _ at eq
    rw [guard,ite_eq_right same] at eq
    cases eq

theorem uncalled (h : Store) :
    initializer h .arrow = some (h.allocate StaticArrow.arrowObject).2 ∧
    (h.allocate StaticArrow.arrowObject).2.extra.names = h.extra.names ∧
    (h.allocate StaticArrow.arrowObject).2.extra.events = h.extra.events := ⟨rfl,rfl,rfl⟩

theorem lookup_twice {k n a b r} (ok : block (.reference k n a b) = some r) :
    ∃ v w, read r.heap "fromParam" = some v ∧ read r.heap "fromBody" = some w ∧
      r.probes = [.same v (num a),.same w (num b)] ∧
      r.heap.extra.events = (if k == .generator then [.parameter,.suspend,.body]
        else [.parameter,.body]) := by
  obtain ⟨_,_,_,_,seen⟩ := exposed ok
  obtain ⟨t,built,ok⟩ := unpack ok
  obtain ⟨_,eq,ok⟩ := unpack ok
  obtain ⟨v,hv,ok⟩ := unpack ok
  obtain ⟨w,hw,ok⟩ := unpack ok
  cases ok
  exact ⟨v,w,hv,hw,rfl,by cases k <;> exact seen⟩

def values (r : Result) : Option V × Option V × List Probe :=
  (read r.heap "fromParam",read r.heap "fromBody",r.probes)

set_option maxHeartbeats 900000 in
theorem captured (k : Kind) (admitted : k.staticForm = true) (n x y : Nat) :
    (block (.reference k n x y)).map values = some
      (some (num n),some (num n),[.same (num n) (num x),.same (num n) (num y)]) := by
  cases k <;> first | rfl | cases admitted

end JsProof.Test262.LiteralMethod
