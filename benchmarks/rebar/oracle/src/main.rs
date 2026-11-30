//! Test-only reference; never linked to or invoked by moregex matching.
use regex_automata::{meta::Regex, util::syntax};
use regex_syntax::{hir::{Class, HirKind}, ParserBuilder};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("property") {
        for name in &args[1..] {
            let hir = ParserBuilder::new().unicode(true).build()
                .parse(&format!(r"\p{{{name}}}")).unwrap();
            match hir.kind() {
                HirKind::Class(Class::Unicode(class)) => {
                    for range in class.ranges() {
                        println!("{},{},{}", name, range.start() as u32, range.end() as u32);
                    }
                }
                HirKind::Literal(literal) => {
                    let value = std::str::from_utf8(&literal.0).unwrap().chars().next().unwrap() as u32;
                    println!("{},{},{}", name, value, value);
                }
                HirKind::Class(Class::Bytes(class)) if class.ranges().is_empty() => {}
                _ => panic!("expected a Unicode property class"),
            }
        }
        return;
    }
    if args.first().map(String::as_str) == Some("tables") {
        for (name, pattern) in [("WORD", r"\w"), ("DIGIT", r"\d"), ("SPACE", r"\s"), ("LETTER", r"\p{L}")] {
            let hir = ParserBuilder::new().unicode(true).build().parse(pattern).unwrap();
            let HirKind::Class(Class::Unicode(class)) = hir.kind() else { panic!("expected Unicode class") };
            for range in class.ranges() {
                println!("{},{},{}", name, range.start() as u32, range.end() as u32);
            }
        }
        return;
    }
    let command = args.first().map(String::as_str);
    let binary = matches!(command, Some("bytes" | "bytes-captures"));
    let captures = matches!(command, Some("captures" | "bytes-captures"));
    let offset = usize::from(binary || captures);
    let haystack = if binary {
        args[offset + 2].as_bytes().chunks_exact(2)
            .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
            .collect::<Vec<_>>()
    } else {
        args[offset + 2].as_bytes().to_vec()
    };
    let re = Regex::builder()
        .configure(Regex::config().utf8_empty(false).nfa_size_limit(Some(100 << 20)))
        .syntax(syntax::Config::new().utf8(false).unicode(args[offset] == "true").case_insensitive(args[offset + 1] == "true"))
        .build_many(&args[offset + 3..]).unwrap();
    if captures {
        for found in re.captures_iter(&haystack) {
            print!("{}", found.pattern().unwrap().as_usize());
            for group in 0..found.group_len() {
                match found.get_group(group) {
                    Some(span) => print!(",{},{}", span.start, span.end),
                    None => print!(",-1,-1"),
                }
            }
            println!();
        }
        return;
    }
    for found in re.find_iter(&haystack) {
        println!("{},{},{}", found.pattern().as_usize(), found.start(), found.end());
    }
}
