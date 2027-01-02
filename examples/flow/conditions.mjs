export function relay(x) {
  return through(x);
}

function through(x) {
  try {
    throw x;
  } catch (caught) {
    return caught;
  } finally {
    x = 0n;
    const side = {};
  }
}

export function failed(x) {
  try {
    return x;
  } finally {
    throw x;
  }
}
