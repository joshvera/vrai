// The external scanner of Spock's grammar.
//
// A `/* .. */` comment may hold others, as in crates/spock_syntax/src/lexer.rs
// (`block_comment`), which a regular expression can't count. A comment that never ends isn't
// a token, so the parser reports it.
//
// `sum` is a keyword only before a binder, `sum x in s` or `sum x: T` (parser.rs `primary`),
// and a name everywhere else, as in `let sum = 1;` and `sum + 1`. Deciding takes three
// tokens, more than the generated lexer sees.

#include "tree_sitter/parser.h"

#include <string.h>

enum TokenType {
  BLOCK_COMMENT,
  SUM,
};

static bool is_space(int32_t c) {
  return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f';
}

static bool is_word_start(int32_t c) {
  return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}

static bool is_word_char(int32_t c) { return is_word_start(c) || (c >= '0' && c <= '9'); }

static void skip_space(TSLexer *lexer) {
  while (is_space(lexer->lookahead)) lexer->advance(lexer, false);
}

// Reads a word into `word` (cut at `size - 1` characters) and returns its length.
static unsigned read_word(TSLexer *lexer, char *word, unsigned size) {
  unsigned length = 0;
  while (is_word_char(lexer->lookahead)) {
    if (length + 1 < size) word[length] = (char)lexer->lookahead;
    length++;
    lexer->advance(lexer, false);
  }
  word[length + 1 < size ? length : size - 1] = '\0';
  return length;
}

// lexer.rs `keywords!`: a keyword is never a binder's name.
static bool is_keyword(const char *word) {
  static const char *const keywords[] = {
    "action", "all", "any", "as", "choose", "const", "else", "exists", "false", "fn",
    "for", "if", "impl", "in", "let", "match", "model", "require", "self", "spec",
    "struct", "trait", "true", "type", "use",
  };
  for (unsigned i = 0; i < sizeof keywords / sizeof keywords[0]; i++) {
    if (strcmp(word, keywords[i]) == 0) return true;
  }
  return false;
}

// `sum`, then a name that isn't a keyword (`_` alone is punctuation), then `in` or a `:` that
// isn't `::`. Only `sum` is the token; the rest is looked at and left for the lexer.
static bool scan_sum(TSLexer *lexer) {
  char word[16];
  if (read_word(lexer, word, sizeof word) != 3 || strcmp(word, "sum") != 0) return false;
  lexer->mark_end(lexer);
  skip_space(lexer);
  if (!is_word_start(lexer->lookahead)) return false;
  unsigned length = read_word(lexer, word, sizeof word);
  if ((length == 1 && word[0] == '_') || (length < sizeof word && is_keyword(word))) return false;
  skip_space(lexer);
  if (lexer->lookahead == ':') {
    lexer->advance(lexer, false);
    if (lexer->lookahead == ':') return false;
  } else if (read_word(lexer, word, sizeof word) != 2 || strcmp(word, "in") != 0) {
    return false;
  }
  lexer->result_symbol = SUM;
  return true;
}

void *tree_sitter_spock_external_scanner_create(void) { return NULL; }

void tree_sitter_spock_external_scanner_destroy(void *payload) { (void)payload; }

unsigned tree_sitter_spock_external_scanner_serialize(void *payload, char *buffer) {
  (void)payload;
  (void)buffer;
  return 0;
}

void tree_sitter_spock_external_scanner_deserialize(void *payload, const char *buffer,
                                                    unsigned length) {
  (void)payload;
  (void)buffer;
  (void)length;
}

bool tree_sitter_spock_external_scanner_scan(void *payload, TSLexer *lexer,
                                             const bool *valid_symbols) {
  (void)payload;
  while (is_space(lexer->lookahead)) lexer->advance(lexer, true);
  if (valid_symbols[SUM] && lexer->lookahead == 's') return scan_sum(lexer);
  if (!valid_symbols[BLOCK_COMMENT]) return false;
  if (lexer->lookahead != '/') return false;
  lexer->advance(lexer, false);
  if (lexer->lookahead != '*') return false;
  lexer->advance(lexer, false);
  unsigned depth = 1;
  while (depth > 0) {
    if (lexer->eof(lexer)) return false;
    if (lexer->lookahead == '/') {
      lexer->advance(lexer, false);
      if (lexer->lookahead == '*') {
        lexer->advance(lexer, false);
        depth++;
      }
    } else if (lexer->lookahead == '*') {
      lexer->advance(lexer, false);
      if (lexer->lookahead == '/') {
        lexer->advance(lexer, false);
        depth--;
      }
    } else {
      lexer->advance(lexer, false);
    }
  }
  lexer->mark_end(lexer);
  lexer->result_symbol = BLOCK_COMMENT;
  return true;
}
