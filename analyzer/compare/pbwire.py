"""Protocol-buffer wire format, just enough to build and edit AnalyzeRequest bytes without any library.

Used by the comparison and self-test scripts of this directory only (not by the product, not by the module).
A message is handled as a list of (field number, wire type, value): value is an int for varint (0), 8 raw bytes
for fixed64 (1), the payload bytes for length-delimited (2), 4 raw bytes for fixed32 (5).
"""

VARINT, I64, LEN, I32 = 0, 1, 2, 5


def _read_varint(b, i):
    shift = value = 0
    while True:
        c = b[i]
        i += 1
        value |= (c & 0x7F) << shift
        if c < 0x80:
            return value, i
        shift += 7


def varint(n):
    if n < 0:
        n += 1 << 64
    out = bytearray()
    while True:
        c = n & 0x7F
        n >>= 7
        if n:
            out.append(c | 0x80)
        else:
            out.append(c)
            return bytes(out)


def parse(b):
    fields, i = [], 0
    while i < len(b):
        key, i = _read_varint(b, i)
        number, wire = key >> 3, key & 7
        if wire == VARINT:
            value, i = _read_varint(b, i)
        elif wire == I64:
            value, i = b[i:i + 8], i + 8
        elif wire == LEN:
            n, i = _read_varint(b, i)
            value, i = b[i:i + n], i + n
        elif wire == I32:
            value, i = b[i:i + 4], i + 4
        else:
            raise ValueError("wire type %d" % wire)
        fields.append((number, wire, value))
    if i != len(b):
        raise ValueError("truncated message")
    return fields


def emit(fields):
    out = bytearray()
    for number, wire, value in fields:
        out += varint(number << 3 | wire)
        if wire == VARINT:
            out += varint(value)
        elif wire == LEN:
            out += varint(len(value)) + value
        else:
            out += value
    return bytes(out)


def msg(*fields):
    """fields: (number, value); int -> varint, bytes -> length-delimited, str -> UTF-8 length-delimited, None -> absent"""
    out = []
    for number, value in fields:
        if value is None:
            continue
        if isinstance(value, bool):
            out.append((number, VARINT, int(value)))
        elif isinstance(value, int):
            out.append((number, VARINT, value))
        elif isinstance(value, str):
            out.append((number, LEN, value.encode("utf-8")))
        else:
            out.append((number, LEN, bytes(value)))
    return emit(out)


def get(fields, number):
    """payloads of every occurrence of a field"""
    return [v for n, _, v in fields if n == number]


def replace(fields, number, wire, values):
    """drop every occurrence of the field and put the given values where the first one was (or at the end)"""
    out, done = [], False
    for n, w, v in fields:
        if n == number:
            if not done:
                out += [(number, wire, x) for x in values]
                done = True
        else:
            out.append((n, w, v))
    if not done:
        out += [(number, wire, x) for x in values]
    return out
