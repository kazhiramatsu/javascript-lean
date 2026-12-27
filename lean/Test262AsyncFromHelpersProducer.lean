import Test262AsyncFromHelpersSyntax

/-!
Only a fixed numeric increment, the exact arguments.length read,
or a side-effect-free result body is admitted. Generator finalizers and
ordinary iterator return methods remain distinguishable in the trace.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncFromHelpers
open AsyncFromSync (take textToken numberToken endObject endFunction start throwSaved
  Wrapper Method Iterator Payload)

def generator (pre : Prelude) (ts : Tokens) : Option (Source × Tokens) := do
  guard (pre.counter = some "finallyCount")
  let (name,ts) ← word (← take [.word "function",.star] ts)
  guard (name == "iterator" || name == "gen")
  let ts ← take [.lp,.rp,.lc,.word "try",.lc] ts
  let (value,ts) ← match poison pre ts with
    | some ts => do
      let ts ← take [.word "p"] (← start "yield" ts)
      pure (Wrapper.poisoned .saved,ts)
    | none => readRejection pre (← start "yield" ts)
  let ts ← take [.rc,.word "finally",.lc] (← ending ts)
  let ts ← take [.rc,.rc] (← one "finallyCount" ts)
  let inner := AsyncFromSync.syncGenerator (.object (.values false value))
  pure (⟨name,true,inner.iter,.finalizer⟩,ts)

/-- A cleanup may return a primitive, nothing or a plain result object.
    A rejected promise inside that object would be unobserved during
    IteratorClose and must never be silently accepted. -/
def cleanupMethod (pre : Prelude) (ts : Tokens) : Option (Method × Tokens) := do
  let ts ← take [.word "return",.lp,.rp,.lc] ts
  let ts ← one "returnCount" ts
  match take [.rc] ts with
  | some ts => pure (.primitive,ts)
  | none =>
    let ts ← start "return" ts
    match numberToken ts with
    | some (_,ts) => pure (.primitive,← endFunction ts)
    | none =>
      let (r,ts) ← normalRecord pre false ts
      let .values _ (.plain _) := r | none
      pure (.object r,← endFunction ts)

def getter (pre : Prelude) (counter name : String) (ts : Tokens) :
    Option (Method × Tokens) := do
  let ts ← take [.word "get",.word name,.lp,.rp,.lc] ts
  let ts ← one counter ts
  match throwSaved (pre.saved == some .catchError) ts with
  | some ts => pure (.getThrows .saved,← endFunction ts)
  | none =>
    let (v,ts) ← word (← start "return" ts)
    let method ← match v with
      | "null" => some Method.nullish
      | "undefined" => some Method.absent
      | _ => none
    pure (method,← endFunction ts)

def counted (pre : Prelude) (m : Method) (ts : Tokens) :
    Option (Iterator × Watch × Tokens) := do
  let ts ← take [.comma] ts
  let (thrower,ts) ← match take [.word "throw",.lp,.rp,.lc] ts with
    | some ts => do
      let (r,ts) ← recordBody pre ts
      pure (r,← take [.comma] ts)
    | none => pure (Method.absent,ts)
  match take [.word "get"] ts with
  | some _ =>
    let (r,ts) ← getter pre "returnCount" "return" ts
    pure (⟨m,r,thrower⟩,.getter .leave,ts)
  | none =>
    let (r,ts) ← cleanupMethod pre ts
    pure (⟨m,r,thrower⟩,.cleanup,ts)

def methods (pre : Prelude) (ts : Tokens) : Option (Iterator × Watch × Tokens) := do
  let ts ← take [.word "next",.lp,.rp,.lc] ts
  let ts ← if pre.counter == some "nextArgumentsLength"
    then arity "nextArgumentsLength" ts else pure ts
  let (m,ts) ← recordBody pre ts
  match pre.counter with
  | none => pure (⟨m,.absent,.absent⟩,.quiet,ts)
  | some "nextArgumentsLength" => pure (⟨m,.absent,.absent⟩,.arity .next,ts)
  | some "returnArgumentsLength" =>
    let ts ← take [.comma,.word "return",.lp,.rp,.lc] ts
    let (r,ts) ← recordBody pre (← arity "returnArgumentsLength" ts)
    let .object (.values _ (.plain _)) := r | none
    pure (⟨m,r,.absent⟩,.arity .leave,ts)
  | some "returnGets" =>
    let (r,ts) ← getter pre "returnGets" "return" (← take [.comma] ts)
    pure (⟨m,r,.absent⟩,.getter .leave,ts)
  | some "throwGets" =>
    let (r,ts) ← getter pre "throwGets" "throw" (← take [.comma] ts)
    pure (⟨m,.absent,r⟩,.getter .raise,ts)
  | some "returnCount" => counted pre m ts
  | _ => none

def readObject (pre : Prelude) (ts : Tokens) : Option (Source × Tokens) := do
  let (decl,ts) ← word ts
  guard (decl == "const" || decl == "var")
  let (name,ts) ← word ts
  guard (name == "obj" || name == "syncIterator")
  let ts ← take [.eq,.lc,.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc] ts
  let ts ← start "return" ts
  match take [.word "this"] ts with
  | some ts =>
    let ts ← take [.comma] (← endFunction ts)
    let (iter,watch,ts) ← methods pre ts
    pure (⟨name,false,iter,watch⟩,← ending (← endObject ts))
  | none =>
    let (iter,watch,ts) ← methods pre (← take [.lc] ts)
    let ts ← endFunction (← endObject ts)
    pure (⟨name,false,iter,watch⟩,← ending (← endObject ts))

def producer (pre : Prelude) (ts : Tokens) : Option (Source × Tokens) := do
  match generator pre ts with
  | some pair => pure pair
  | none => readObject pre ts

def useSource (source : Source) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word source.name] ts
  if source.invoke then take [.lp,.rp] ts else pure ts

end JsProof.Test262.AsyncFromHelpers
